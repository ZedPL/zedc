# ZedPL Universal Installer for Windows (https://zedpl.org/install.ps1)
# Installs zedc.exe, zedc-cross.exe, zedi.exe, and zedsh.exe plus pure-Zed runtime
# (lib\zed\rt\libzed_rt_pure.a, lib\zed\rt\zed_start.o), orthogonal backend dynlibs
# (lib\zed\backends\libzed_*), and 3-tier libzed (lib\libzed\{src,zir,libzed.dll,.zed_meta})
# with mandatory SHA-256 verification, preflight check of all binaries, exit-code
# verification on --version before swap, monotonic libzed timestamp preservation,
# rollback-safe activation, and exact normalized User PATH entry matching.
$ErrorActionPreference = "Stop"

function Normalize-PathEntry {
  param([string]$PathValue)
  if ([string]::IsNullOrWhiteSpace($PathValue)) { return "" }
  $Cleaned = $PathValue.Trim().Trim('"').Trim().Replace('/', '\')
  if ([string]::IsNullOrWhiteSpace($Cleaned)) { return "" }
  $IsUnc = $Cleaned.StartsWith('\\')
  $Body = if ($IsUnc) { $Cleaned.Substring(2) } else { $Cleaned }
  while ($Body.Contains('\\')) {
    $Body = $Body.Replace('\\', '\')
  }
  $Cleaned = if ($IsUnc) { '\\' + $Body } else { $Body }
  if ($Cleaned -notmatch '%[^%]+%') {
    try {
      if ([System.IO.Path]::IsPathRooted($Cleaned)) {
        $Cleaned = [System.IO.Path]::GetFullPath($Cleaned)
      }
    } catch {
      # Keep syntactically normalized entry if host path APIs reject non-canonical forms.
    }
  }
  while ($Cleaned.Contains('\.\')) {
    $Cleaned = $Cleaned.Replace('\.\', '\')
  }
  while ($Cleaned.Length -gt 2 -and $Cleaned.EndsWith('\.')) {
    $Cleaned = $Cleaned.Substring(0, $Cleaned.Length - 2)
  }
  while ($Cleaned.StartsWith('.\') -and $Cleaned -ne '.') {
    $Cleaned = $Cleaned.Substring(2)
  }
  if ($Cleaned -notmatch '^[A-Za-z]:\\$' -and $Cleaned -ne '\') {
    $Cleaned = $Cleaned.TrimEnd('\')
  }
  return $Cleaned
}

function Copy-TreePreserveUtc {
  param(
    [Parameter(Mandatory=$true)][string]$SourceDir,
    [Parameter(Mandatory=$true)][string]$DestDir
  )
  New-Item -ItemType Directory -Path $DestDir -Force | Out-Null
  $RootFull = [System.IO.Path]::GetFullPath($SourceDir).TrimEnd('\')
  $Dirs = @(Get-ChildItem -LiteralPath $RootFull -Recurse -Directory -Force | Sort-Object FullName)
  foreach ($D in $Dirs) {
    if ($D.Attributes -band [System.IO.FileAttributes]::ReparsePoint) {
      throw "Symlink/reparse point forbidden inside 3-tier libzed tree: $($D.FullName)"
    }
    $Rel = $D.FullName.Substring($RootFull.Length).TrimStart('\')
    New-Item -ItemType Directory -Path (Join-Path $DestDir $Rel) -Force | Out-Null
  }
  $Files = @(Get-ChildItem -LiteralPath $RootFull -Recurse -File -Force | Sort-Object FullName)
  foreach ($F in $Files) {
    if ($F.Attributes -band [System.IO.FileAttributes]::ReparsePoint) {
      throw "Symlink/reparse point forbidden inside 3-tier libzed tree: $($F.FullName)"
    }
    $Rel = $F.FullName.Substring($RootFull.Length).TrimStart('\')
    $DstFile = Join-Path $DestDir $Rel
    [System.IO.File]::Copy($F.FullName, $DstFile, $true)
    [System.IO.File]::SetLastWriteTimeUtc($DstFile, $F.LastWriteTimeUtc)
  }
}

function Test-Libzed3TierTree {
  param([Parameter(Mandatory=$true)][string]$RootDir)
  if (-not (Test-Path -LiteralPath $RootDir -PathType Container)) {
    throw "3-tier libzed directory missing: $RootDir"
  }
  $RootItem = Get-Item -LiteralPath $RootDir -Force
  if ($RootItem.Attributes -band [System.IO.FileAttributes]::ReparsePoint) {
    throw "3-tier libzed directory must not be a symlink/reparse point: $RootDir"
  }
  $AllEntries = @(Get-ChildItem -LiteralPath $RootDir -Recurse -Force)
  foreach ($Entry in $AllEntries) {
    if ($Entry.Attributes -band [System.IO.FileAttributes]::ReparsePoint) {
      throw "Symlink/reparse point forbidden inside 3-tier libzed tree: $($Entry.FullName)"
    }
  }
  $MetaPath = Join-Path $RootDir ".zed_meta"
  $LibPath = Join-Path $RootDir "libzed.dll"
  $SrcDir = Join-Path $RootDir "src"
  $ZirDir = Join-Path $RootDir "zir"
  if (-not (Test-Path -LiteralPath $MetaPath -PathType Leaf) -or ((Get-Item -LiteralPath $MetaPath -Force).Length -le 0)) {
    throw "3-tier libzed .zed_meta missing or empty: $MetaPath"
  }
  if (-not (Test-Path -LiteralPath $LibPath -PathType Leaf) -or ((Get-Item -LiteralPath $LibPath -Force).Length -le 0)) {
    throw "3-tier libzed library missing or empty: $LibPath"
  }
  if (-not (Test-Path -LiteralPath $ZirDir -PathType Container)) {
    throw "3-tier libzed zir directory missing: $ZirDir"
  }
  $MetaMap = @{}
  foreach ($Line in @(Get-Content -LiteralPath $MetaPath)) {
    $Trimmed = $Line.TrimEnd("`r")
    $EqIdx = $Trimmed.IndexOf('=')
    if ($EqIdx -gt 0) {
      $K = $Trimmed.Substring(0, $EqIdx)
      $V = $Trimmed.Substring($EqIdx + 1)
      if (-not $MetaMap.ContainsKey($K)) { $MetaMap[$K] = $V }
    }
  }
  if ($MetaMap["schema_version"] -ne "libzed.meta/v1") {
    throw "Invalid .zed_meta schema_version '$($MetaMap['schema_version'])' in $MetaPath"
  }
  if ($MetaMap["tier3_lib"] -ne "libzed.dll") {
    throw "Invalid .zed_meta tier3_lib '$($MetaMap['tier3_lib'])' in $MetaPath (expected libzed.dll)"
  }
  $ZeroSource = $MetaMap["tier_mode"] -eq "zero-source"
  $SrcFiles = @()
  if ($ZeroSource) {
    if (Test-Path -LiteralPath $SrcDir) { throw "Unexpected src directory in zero-source library: $SrcDir" }
  } else {
    if (-not (Test-Path -LiteralPath $SrcDir -PathType Container)) { throw "3-tier libzed src directory missing: $SrcDir" }
    $SrcFiles = @(Get-ChildItem -LiteralPath $SrcDir -Recurse -File -Filter "*.zed" -Force)
  }
  $ZirFiles = @(Get-ChildItem -LiteralPath $ZirDir -Recurse -File -Filter "*.zir" -Force)
  if (-not $ZeroSource -and ($MetaMap["profile"] -ne "zero-source") -and ($SrcFiles.Count -eq 0)) {
    throw "3-tier libzed src directory has no .zed files: $SrcDir"
  }
  if ($ZirFiles.Count -eq 0) {
    throw "3-tier libzed zir directory has no .zir files: $ZirDir"
  }
  [int64]$MaxSrc = [int64]::MinValue
  foreach ($F in $SrcFiles) {
    if ($F.Length -le 0) { throw "Empty Tier-1 .zed file: $($F.FullName)" }
    [int64]$Epoch = [DateTimeOffset]::new($F.LastWriteTimeUtc).ToUnixTimeSeconds()
    if ($Epoch -gt $MaxSrc) { $MaxSrc = $Epoch }
  }
  [int64]$MinZir = [int64]::MaxValue
  [int64]$MaxZir = [int64]::MinValue
  foreach ($F in $ZirFiles) {
    if ($F.Length -le 0) { throw "Empty Tier-2 .zir file: $($F.FullName)" }
    [int64]$Epoch = [DateTimeOffset]::new($F.LastWriteTimeUtc).ToUnixTimeSeconds()
    if ($Epoch -lt $MinZir) { $MinZir = $Epoch }
    if ($Epoch -gt $MaxZir) { $MaxZir = $Epoch }
  }
  [int64]$LibEpoch = [DateTimeOffset]::new((Get-Item -LiteralPath $LibPath -Force).LastWriteTimeUtc).ToUnixTimeSeconds()
  [int64]$MetaEpoch = [DateTimeOffset]::new((Get-Item -LiteralPath $MetaPath -Force).LastWriteTimeUtc).ToUnixTimeSeconds()
  if (($SrcFiles.Count -gt 0) -and ($MaxSrc -ge $MinZir)) {
    throw "3-tier libzed monotonic mtime violation: max(src)=$MaxSrc >= min(zir)=$MinZir"
  }
  if (($MinZir -gt $MaxZir) -or ($MaxZir -ge $LibEpoch)) {
    throw "3-tier libzed monotonic mtime violation: max(zir)=$MaxZir >= mtime(libzed.dll)=$LibEpoch"
  }
  if ($MaxZir -ge $MetaEpoch) {
    throw "3-tier libzed monotonic mtime violation: max(zir)=$MaxZir >= mtime(.zed_meta)=$MetaEpoch"
  }
}

function Assert-NotLibzedSourceCheckout {
  param([Parameter(Mandatory=$true)][string]$TargetDir)
  if (Test-Path -LiteralPath $TargetDir -PathType Container) {
    $GitPath = Join-Path $TargetDir ".git"
    $ManifestPath = Join-Path $TargetDir "zed.manifest"
    if ((Test-Path -LiteralPath $GitPath) -or (Test-Path -LiteralPath $ManifestPath)) {
      throw "error: refusing to overwrite libzed source checkout at '$TargetDir' (contains .git or zed.manifest); unset ZED_LIBZED_DIR or choose an install directory"
    }
  }
}

$Repo = "ZedPL/zedc"
$Version = if ($env:ZED_VERSION) { $env:ZED_VERSION } else { "latest" }
$InstallDir = if ($env:ZED_INSTALL_DIR) { $env:ZED_INSTALL_DIR } else { Join-Path $env:LOCALAPPDATA "Programs\zedpl\bin" }

$Arch = [System.Runtime.InteropServices.RuntimeInformation]::OSArchitecture.ToString().ToLowerInvariant()
switch ($Arch) {
  "x64"   { $ArchTag = "x86_64" }
  "arm64" { $ArchTag = "aarch64" }
  default { throw "Unsupported Windows architecture: $Arch" }
}
$Target = "$ArchTag-windows"

if ($Version -eq "latest") {
  $ApiUrl = if ($env:ZED_RELEASES_API_URL) { $env:ZED_RELEASES_API_URL } else { "https://api.github.com/repos/$Repo/releases/latest" }
  $Release = Invoke-RestMethod -Uri $ApiUrl -Headers @{ "User-Agent" = "zedpl-installer" }
  $Version = $Release.tag_name
  if (-not $Version) { throw "Could not resolve latest release tag from GitHub." }
}

$Version = $Version.Trim()
if (-not $Version.StartsWith("v")) {
  $Version = "v$Version"
}

$Archive = "zedpl-$Version-$Target.zip"
$BaseUrl = if ($env:ZED_DOWNLOAD_BASE_URL) { $env:ZED_DOWNLOAD_BASE_URL } else { "https://github.com/$Repo/releases/download/$Version" }
$TmpDir = Join-Path ([System.IO.Path]::GetTempPath()) ("zedpl-install-" + [System.Guid]::NewGuid().ToString("N"))
$StageDir = $null
$RestorePending = $false
New-Item -ItemType Directory -Path $TmpDir | Out-Null

try {
  $ArchivePath = Join-Path $TmpDir $Archive
  $SumsPath = Join-Path $TmpDir "SHA256SUMS.txt"
  Write-Host "Downloading $Archive ($Version)..."
  Invoke-WebRequest -Uri "$BaseUrl/$Archive" -OutFile $ArchivePath
  Invoke-WebRequest -Uri "$BaseUrl/SHA256SUMS.txt" -OutFile $SumsPath

  $MatchingHashes = @(
    Get-Content $SumsPath | ForEach-Object { $_.TrimEnd("`r") } | Where-Object {
      $_ -match "^[0-9a-fA-F]{64}\s+\*?$([regex]::Escape($Archive))$"
    } | ForEach-Object {
      ($_.Trim() -split "\s+")[0].ToLowerInvariant()
    } | Select-Object -Unique
  )
  if ($MatchingHashes.Count -eq 0) { throw "Checksum entry for $Archive missing from SHA256SUMS.txt." }
  if ($MatchingHashes.Count -gt 1) { throw "Conflicting SHA-256 entries for $Archive in SHA256SUMS.txt." }
  $Expected = $MatchingHashes[0]
  $Actual = (Get-FileHash -Path $ArchivePath -Algorithm SHA256).Hash.ToLowerInvariant()
  if ($Actual -notmatch '^[0-9a-f]{64}$') {
    throw "Invalid computed SHA-256 digest for ${Archive}: $Actual"
  }
  if ($Actual -ne $Expected) {
    throw "SHA-256 mismatch for ${Archive}: expected $Expected, got $Actual"
  }
  Write-Host "SHA-256 verified ($Actual)"

  $ExtractDir = Join-Path $TmpDir "extract"
  Expand-Archive -Path $ArchivePath -DestinationPath $ExtractDir -Force

  # Preflight all binaries in the extracted archive before touching $InstallDir.
  $SrcRoot = Join-Path $ExtractDir "zedpl-$Version-$Target"
  $SrcBinDir = Join-Path $SrcRoot "bin"
  $SrcPureRtArchive = Join-Path $SrcRoot "lib\zed\rt\libzed_rt_pure.a"
  $SrcPureStartObj = Join-Path $SrcRoot "lib\zed\rt\zed_start.o"
  $SrcBackendsDir = Join-Path $SrcRoot "lib\zed\backends"
  $SrcLibzedDir = Join-Path $SrcRoot "lib\libzed"

  if ((Test-Path -Path (Join-Path $SrcBinDir "lib")) -or (Test-Path -Path (Join-Path $SrcBinDir "lib64"))) {
    throw "Forbidden bin\lib directory present in archive: $(Join-Path $SrcBinDir 'lib')"
  }

  $SrcCross = Join-Path $SrcBinDir "zedc-cross.exe"
  $HasCross = Test-Path -Path $SrcCross -PathType Leaf
  if ($HasCross) {
    $Bins = @("zedc.exe", "zedc-cross.exe", "zedi.exe", "zedsh.exe")
  } elseif ($env:ZED_REQUIRE_CROSS -eq "1") {
    throw "Expected cross-compiler binary missing from archive: zedc-cross.exe"
  } else {
    $Bins = @("zedc.exe", "zedi.exe", "zedsh.exe")
  }

  foreach ($Bin in $Bins) {
    $Src = Join-Path $SrcBinDir $Bin
    if (-not (Test-Path -Path $Src -PathType Leaf)) {
      throw "Expected binary missing from archive: $Bin"
    }
  }
  $HasPureRtArchive = (Test-Path -Path $SrcPureRtArchive -PathType Leaf) -and ((Get-Item $SrcPureRtArchive).Length -gt 0)
  $HasPureStartObj = (Test-Path -Path $SrcPureStartObj -PathType Leaf) -and ((Get-Item $SrcPureStartObj).Length -gt 0)
  $AnyPureRtPresent = (Test-Path -Path $SrcPureRtArchive) -or (Test-Path -Path $SrcPureStartObj)
  if (($env:ZED_REQUIRE_PURE_RT -eq "1" -or $AnyPureRtPresent) -and (-not $HasPureRtArchive -or -not $HasPureStartObj)) {
    throw "Expected pure-Zed runtime files (lib\zed\rt\libzed_rt_pure.a, lib\zed\rt\zed_start.o) missing or empty in archive."
  }

  $BackendFiles = @()
  if (Test-Path -Path $SrcBackendsDir -PathType Container) {
    $BackendFiles = @(Get-ChildItem -Path $SrcBackendsDir -Filter "libzed_*" -File)
  }
  if ($env:ZED_REQUIRE_BACKENDS -eq "1" -and $BackendFiles.Count -eq 0) {
    throw "Expected backend dynlibs missing from archive: lib\zed\backends\libzed_*"
  }
  foreach ($BeFile in $BackendFiles) {
    if ($BeFile.Length -le 0) {
      throw "Empty backend dynlib in archive: $($BeFile.Name)"
    }
  }

  $HasLibzed = Test-Path -LiteralPath $SrcLibzedDir -PathType Container
  if (($env:ZED_REQUIRE_LIBZED -eq "1") -and (-not $HasLibzed)) {
    throw "Expected 3-tier libzed directory missing from archive: lib\libzed"
  }
  if ($HasLibzed) {
    Test-Libzed3TierTree -RootDir $SrcLibzedDir
  }

  # Normalize slashes/dot segments (e.g. \bin\., \bin///) and strip leaf '\bin' so backend
  # dynlibs land in <prefix>\lib\zed\backends\ and NEVER in <prefix>\bin\lib\...
  $TrimmedInstallDir = Normalize-PathEntry $InstallDir
  if ($TrimmedInstallDir -match '(^|\\)\.\.(\\|$)') {
    throw "Refusing path traversal in install directory: $InstallDir"
  }
  $InstallDir = $TrimmedInstallDir
  $InstallLeaf = Split-Path -Path $TrimmedInstallDir -Leaf
  if ([string]::Equals($InstallLeaf, "bin", [System.StringComparison]::OrdinalIgnoreCase)) {
    $PrefixDir = Split-Path -Path $TrimmedInstallDir -Parent
  } else {
    $PrefixDir = $TrimmedInstallDir
  }
  $RtPureDir = Normalize-PathEntry (Join-Path $PrefixDir "lib\zed\rt")
  $DefaultBackendsDir = Normalize-PathEntry (Join-Path $PrefixDir "lib\zed\backends")
  $DefaultLibzedDir = Normalize-PathEntry (Join-Path $PrefixDir "lib\libzed")
  $BackendsDir = if ($env:ZED_LIB_DIR) {
    Normalize-PathEntry $env:ZED_LIB_DIR
  } else {
    $DefaultBackendsDir
  }
  $LibzedDir = if ($env:ZED_LIBZED_DIR) {
    Normalize-PathEntry $env:ZED_LIBZED_DIR
  } else {
    $DefaultLibzedDir
  }
  $NormBackendsCheck = ("\" + $BackendsDir.Replace('/', '\').ToLowerInvariant() + "\")
  if ($NormBackendsCheck.Contains('\bin\lib\') -or $NormBackendsCheck.Contains('\bin\lib64\')) {
    throw "Refusing forbidden bin\lib backend directory: $BackendsDir"
  }

  $CheckRtPureDir = Normalize-PathEntry $RtPureDir
  if ($CheckRtPureDir -match '(^|\\)\.\.(\\|$)') {
    throw "Refusing path traversal in pure-Zed runtime directory: $RtPureDir"
  }
  if ($CheckRtPureDir -match '(?i)(^|\\)bin\\lib(64)?(\\|$)') {
    throw "Refusing forbidden bin\lib pure-Zed runtime directory: $RtPureDir"
  }
  $CheckBackendsDir = Normalize-PathEntry $BackendsDir
  if ($CheckBackendsDir -match '(^|\\)\.\.(\\|$)') {
    throw "Refusing path traversal in backend directory: $BackendsDir"
  }
  if ($CheckBackendsDir -match '(?i)(^|\\)bin\\lib(64)?(\\|$)') {
    throw "Refusing forbidden bin\lib backend directory: $BackendsDir"
  }
  $CheckLibzedDir = Normalize-PathEntry $LibzedDir
  if ($CheckLibzedDir -match '(^|\\)\.\.(\\|$)') {
    throw "Refusing path traversal in libzed directory: $LibzedDir"
  }
  if ($CheckLibzedDir -match '(?i)(^|\\)bin\\lib(64)?(\\|$)') {
    throw "Refusing forbidden bin\lib libzed directory: $LibzedDir"
  }
  Assert-NotLibzedSourceCheckout -TargetDir $LibzedDir

  New-Item -ItemType Directory -Path $InstallDir -Force | Out-Null
  $StageDir = Join-Path $InstallDir (".zedpl-stage-" + [System.Guid]::NewGuid().ToString("N"))
  $BackupDir = Join-Path $StageDir "backup"
  $StageBackendsDir = Join-Path $StageDir "backends"
  $BackupBackendsDir = Join-Path $BackupDir "backends"
  $StageLibzedDir = Join-Path $StageDir "libzed"
  $BackupLibzedDir = Join-Path $BackupDir "libzed"
  New-Item -ItemType Directory -Path $StageDir -Force | Out-Null
  New-Item -ItemType Directory -Path $BackupDir -Force | Out-Null

  foreach ($Bin in $Bins) {
    Copy-Item -Path (Join-Path $SrcBinDir $Bin) -Destination (Join-Path $StageDir $Bin) -Force
  }
  if ($HasPureRtArchive) {
    Copy-Item -Path $SrcPureRtArchive -Destination (Join-Path $StageDir "libzed_rt_pure.a") -Force
  }
  if ($HasPureStartObj) {
    Copy-Item -Path $SrcPureStartObj -Destination (Join-Path $StageDir "zed_start.o") -Force
  }
  if ($BackendFiles.Count -gt 0) {
    New-Item -ItemType Directory -Path $StageBackendsDir -Force | Out-Null
    foreach ($BeFile in $BackendFiles) {
      Copy-Item -Path $BeFile.FullName -Destination (Join-Path $StageBackendsDir $BeFile.Name) -Force
    }
  }
  if ($HasLibzed) {
    Copy-TreePreserveUtc -SourceDir $SrcLibzedDir -DestDir $StageLibzedDir
    Test-Libzed3TierTree -RootDir $StageLibzedDir
  }

  # Verify --version exit code on every staged binary before swapping into $InstallDir.
  $ZedcVerOut = $null
  foreach ($Bin in $Bins) {
    $StagedBin = Join-Path $StageDir $Bin
    $global:LASTEXITCODE = $null
    $VerOut = & $StagedBin --version 2>&1
    $ExitCode = $LASTEXITCODE
    if ($null -eq $ExitCode -or $ExitCode -ne 0) {
      throw "Pre-install verification failed for $Bin --version (exit $ExitCode); active installation untouched."
    }
    $Banner = [string](@($VerOut)[0])
    $Fields = $Banner.Trim() -split '\s+'
    if ($Fields.Count -lt 2 -or ($Fields[1] -creplace '^v', '') -cne $Version.Substring(1)) {
      throw "Pre-install verification failed for $Bin --version: expected $Version, got '$Banner'."
    }
    if ($Bin -eq "zedc.exe") {
      $ZedcVerOut = $VerOut
    }
  }

  # Rollback-safe swap: back up existing binaries, pure-Zed runtime, backend dynlibs, and 3-tier libzed first.
  $BackedUp = @()
  $BackedUpRt = @()
  $BackedUpBackends = @()
  $BackedUpLibzed = $false
  $ActivationStarted = $false
  $RtSwaps = @()
  if ($HasPureRtArchive) {
    $RtSwaps += @{ Name = "libzed_rt_pure.a"; Dir = $RtPureDir; Dest = (Join-Path $RtPureDir "libzed_rt_pure.a") }
  }
  if ($HasPureStartObj) {
    $RtSwaps += @{ Name = "zed_start.o"; Dir = $RtPureDir; Dest = (Join-Path $RtPureDir "zed_start.o") }
  }
  try {
    foreach ($Bin in $Bins) {
      $Dest = Join-Path $InstallDir $Bin
      if (Test-Path -Path $Dest -PathType Leaf) {
        Move-Item -Path $Dest -Destination (Join-Path $BackupDir $Bin) -Force
        $BackedUp += $Bin
      }
    }
    foreach ($Rt in $RtSwaps) {
      New-Item -ItemType Directory -Path $Rt.Dir -Force | Out-Null
      if (Test-Path -Path $Rt.Dest -PathType Leaf) {
        Move-Item -Path $Rt.Dest -Destination (Join-Path $BackupDir $Rt.Name) -Force
        $BackedUpRt += $Rt
      }
    }
    if ($BackendFiles.Count -gt 0) {
      New-Item -ItemType Directory -Path $BackendsDir -Force | Out-Null
      New-Item -ItemType Directory -Path $BackupBackendsDir -Force | Out-Null
      foreach ($BeFile in $BackendFiles) {
        $BeDest = Join-Path $BackendsDir $BeFile.Name
        if (Test-Path -Path $BeDest -PathType Leaf) {
          Move-Item -Path $BeDest -Destination (Join-Path $BackupBackendsDir $BeFile.Name) -Force
          $BackedUpBackends += $BeFile.Name
        }
      }
    }
    if ($HasLibzed) {
      $LibzedParent = Split-Path -Path $LibzedDir -Parent
      if ($LibzedParent) {
        New-Item -ItemType Directory -Path $LibzedParent -Force | Out-Null
      }
      if (Test-Path -LiteralPath $LibzedDir) {
        Assert-NotLibzedSourceCheckout -TargetDir $LibzedDir
        Copy-TreePreserveUtc -SourceDir $LibzedDir -DestDir $BackupLibzedDir
        $BackedUpLibzed = $true
        Remove-Item -LiteralPath $LibzedDir -Recurse -Force
      }
    }
    $ActivationStarted = $true
    foreach ($Bin in $Bins) {
      Move-Item -Path (Join-Path $StageDir $Bin) -Destination (Join-Path $InstallDir $Bin) -Force
    }
    foreach ($Rt in $RtSwaps) {
      Move-Item -Path (Join-Path $StageDir $Rt.Name) -Destination $Rt.Dest -Force
    }
    foreach ($BeFile in $BackendFiles) {
      Move-Item -Path (Join-Path $StageBackendsDir $BeFile.Name) -Destination (Join-Path $BackendsDir $BeFile.Name) -Force
    }
    if ($HasLibzed) {
      Copy-TreePreserveUtc -SourceDir $StageLibzedDir -DestDir $LibzedDir
      Test-Libzed3TierTree -RootDir $LibzedDir
    }
  } catch {
    $RestorePending = $true
    if ($ActivationStarted) {
      foreach ($Bin in $Bins) {
        $Dest = Join-Path $InstallDir $Bin
        if (Test-Path -Path $Dest -PathType Leaf) {
          Remove-Item -Path $Dest -Force -ErrorAction SilentlyContinue
        }
      }
      foreach ($Rt in $RtSwaps) {
        if (Test-Path -Path $Rt.Dest -PathType Leaf) {
          Remove-Item -Path $Rt.Dest -Force -ErrorAction SilentlyContinue
        }
      }
      foreach ($BeFile in $BackendFiles) {
        $BeDest = Join-Path $BackendsDir $BeFile.Name
        if (Test-Path -Path $BeDest -PathType Leaf) {
          Remove-Item -Path $BeDest -Force -ErrorAction SilentlyContinue
        }
      }
    }
    if (($BackedUpLibzed -or ($ActivationStarted -and $HasLibzed)) -and (Test-Path -LiteralPath $LibzedDir)) {
      Remove-Item -LiteralPath $LibzedDir -Recurse -Force -ErrorAction SilentlyContinue
    }
    foreach ($Bin in $BackedUp) {
      $BackupPath = Join-Path $BackupDir $Bin
      if (Test-Path -Path $BackupPath -PathType Leaf) {
        Move-Item -Path $BackupPath -Destination (Join-Path $InstallDir $Bin) -Force -ErrorAction Stop
      }
    }
    foreach ($Rt in $BackedUpRt) {
      $BackupPath = Join-Path $BackupDir $Rt.Name
      if (Test-Path -Path $BackupPath -PathType Leaf) {
        Move-Item -Path $BackupPath -Destination $Rt.Dest -Force -ErrorAction Stop
      }
    }
    foreach ($BeName in $BackedUpBackends) {
      $BackupPath = Join-Path $BackupBackendsDir $BeName
      if (Test-Path -Path $BackupPath -PathType Leaf) {
        Move-Item -Path $BackupPath -Destination (Join-Path $BackendsDir $BeName) -Force -ErrorAction Stop
      }
    }
    if ($BackedUpLibzed -and (Test-Path -LiteralPath $BackupLibzedDir)) {
      Copy-TreePreserveUtc -SourceDir $BackupLibzedDir -DestDir $LibzedDir
    }
    $RestorePending = $false
    throw
  }

  Remove-Item -Path $StageDir -Recurse -Force -ErrorAction SilentlyContinue
  $StageDir = $null

  if ($env:ZED_NO_MODIFY_PATH -ne "1") {
    $NormalizedInstallDir = Normalize-PathEntry $InstallDir
    $ExpandedInstallDir = Normalize-PathEntry ([Environment]::ExpandEnvironmentVariables($InstallDir))
    $AlreadyInMachinePath = $false
    try {
      $MachKey = [Microsoft.Win32.Registry]::LocalMachine.OpenSubKey("SYSTEM\CurrentControlSet\Control\Session Manager\Environment", $false)
      if ($MachKey) {
        try {
          $MachPath = [string]$MachKey.GetValue("Path", "", [Microsoft.Win32.RegistryValueOptions]::DoNotExpandEnvironmentNames)
          foreach ($RawEntry in @($MachPath -split ';' | Where-Object { -not [string]::IsNullOrWhiteSpace($_) })) {
            $NormM = Normalize-PathEntry $RawEntry
            $ExpM = Normalize-PathEntry ([Environment]::ExpandEnvironmentVariables($RawEntry))
            if (
              ($NormM -and [string]::Equals($NormM, $NormalizedInstallDir, [System.StringComparison]::OrdinalIgnoreCase)) -or
              ($ExpM -and [string]::Equals($ExpM, $ExpandedInstallDir, [System.StringComparison]::OrdinalIgnoreCase))
            ) {
              $AlreadyInMachinePath = $true
              break
            }
          }
        } finally {
          $MachKey.Dispose()
        }
      }
    } catch {
      # Ignore non-fatal machine registry read errors on restricted accounts.
    }

    $EnvKey = [Microsoft.Win32.Registry]::CurrentUser.CreateSubKey("Environment")
    try {
      $HasPathValue = $EnvKey.GetValueNames() -contains "Path"
      $UserPath = if ($HasPathValue) {
        [string]$EnvKey.GetValue("Path", "", [Microsoft.Win32.RegistryValueOptions]::DoNotExpandEnvironmentNames)
      } else {
        ""
      }
      $PathEntries = @()
      if ($UserPath) {
        $PathEntries = $UserPath -split ';' | Where-Object { -not [string]::IsNullOrWhiteSpace($_) }
      }
      $AlreadyInPath = $AlreadyInMachinePath
      if (-not $AlreadyInPath) {
        foreach ($RawEntry in $PathEntries) {
          $NormalizedEntry = Normalize-PathEntry $RawEntry
          $ExpandedEntry = Normalize-PathEntry ([Environment]::ExpandEnvironmentVariables($RawEntry))
          if (
            ($NormalizedEntry -and [string]::Equals($NormalizedEntry, $NormalizedInstallDir, [System.StringComparison]::OrdinalIgnoreCase)) -or
            ($ExpandedEntry -and [string]::Equals($ExpandedEntry, $ExpandedInstallDir, [System.StringComparison]::OrdinalIgnoreCase))
          ) {
            $AlreadyInPath = $true
            break
          }
        }
      }
      $ExistingKind = if ($HasPathValue) {
        $EnvKey.GetValueKind("Path")
      } else {
        [Microsoft.Win32.RegistryValueKind]::ExpandString
      }
      $NeedsExpandRepair = $HasPathValue -and
        ($ExistingKind -ne [Microsoft.Win32.RegistryValueKind]::ExpandString) -and
        ($UserPath -match '%[^%]+%')
      if (-not $AlreadyInPath) {
        $TrimmedUserPath = $UserPath.TrimEnd(';')
        $NewPath = if ($TrimmedUserPath) { "$TrimmedUserPath;$InstallDir" } else { $InstallDir }
        $WriteKind = if ($ExistingKind -eq [Microsoft.Win32.RegistryValueKind]::ExpandString -or $NewPath -match '%[^%]+%') {
          [Microsoft.Win32.RegistryValueKind]::ExpandString
        } else {
          $ExistingKind
        }
        $EnvKey.SetValue("Path", $NewPath, $WriteKind)
        # Broadcast WM_SETTINGCHANGE without rewriting Path as REG_SZ via SetEnvironmentVariable.
        $NotifyVar = "ZEDPL_ENV_NOTIFY_" + [System.Guid]::NewGuid().ToString("N")
        [Environment]::SetEnvironmentVariable($NotifyVar, "1", "User")
        [Environment]::SetEnvironmentVariable($NotifyVar, $null, "User")
        Write-Host "Added $InstallDir to your User PATH (restart terminal to take effect)."
      } elseif ($NeedsExpandRepair) {
        $EnvKey.SetValue("Path", $UserPath, [Microsoft.Win32.RegistryValueKind]::ExpandString)
        $NotifyVar = "ZEDPL_ENV_NOTIFY_" + [System.Guid]::NewGuid().ToString("N")
        [Environment]::SetEnvironmentVariable($NotifyVar, "1", "User")
        [Environment]::SetEnvironmentVariable($NotifyVar, $null, "User")
        Write-Host "Repaired User PATH registry type to REG_EXPAND_SZ."
      }
    } finally {
      if ($EnvKey) { $EnvKey.Dispose() }
    }

    # Also update current process PATH so zedc/zedc-cross/zedi/zedsh work immediately in this session.
    $InProcPath = $false
    foreach ($RawEntry in @(([string]$env:Path) -split ';' | Where-Object { -not [string]::IsNullOrWhiteSpace($_) })) {
      $NormP = Normalize-PathEntry $RawEntry
      $ExpP = Normalize-PathEntry ([Environment]::ExpandEnvironmentVariables($RawEntry))
      if (
        ($NormP -and [string]::Equals($NormP, $NormalizedInstallDir, [System.StringComparison]::OrdinalIgnoreCase)) -or
        ($ExpP -and [string]::Equals($ExpP, $ExpandedInstallDir, [System.StringComparison]::OrdinalIgnoreCase))
      ) {
        $InProcPath = $true
        break
      }
    }
    if (-not $InProcPath) {
      $env:Path = if ($env:Path) { "$($env:Path.TrimEnd(';'));$InstallDir" } else { $InstallDir }
    }
  }

  if ($HasCross) {
    Write-Host "Installed zedc.exe, zedc-cross.exe, zedi.exe, and zedsh.exe to $InstallDir"
  } else {
    Write-Host "Installed zedc.exe, zedi.exe, and zedsh.exe to $InstallDir"
  }
  if ($BackendFiles.Count -gt 0) {
    Write-Host "Installed backend dynlibs to $BackendsDir"
  }
  if ($HasLibzed) {
    Write-Host "Installed 3-tier libzed to $LibzedDir"
  }
  if ($ZedcVerOut) { Write-Host $ZedcVerOut }
} finally {
  if ($RestorePending) {
    Write-Warning "Rollback could not finish. Recover the previous installation from $BackupDir"
  } elseif ($StageDir) {
    Remove-Item -Path $StageDir -Recurse -Force -ErrorAction SilentlyContinue
  }
  Remove-Item -Path $TmpDir -Recurse -Force -ErrorAction SilentlyContinue
}

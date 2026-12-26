# ZedPL Universal Installer for Windows (https://zedpl.org/install.ps1)
# Installs zedc.exe, zedi.exe, and zedsh.exe with mandatory SHA-256 verification,
# preflight check of all three binaries, exit-code verification on --version before swap,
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
  if ($Cleaned -notmatch '^[A-Za-z]:\\$' -and $Cleaned -ne '\') {
    $Cleaned = $Cleaned.TrimEnd('\')
  }
  return $Cleaned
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
New-Item -ItemType Directory -Path $TmpDir | Out-Null

try {
  $ArchivePath = Join-Path $TmpDir $Archive
  $SumsPath = Join-Path $TmpDir "SHA256SUMS.txt"
  Write-Host "Downloading $Archive ($Version)..."
  Invoke-WebRequest -Uri "$BaseUrl/$Archive" -OutFile $ArchivePath
  Invoke-WebRequest -Uri "$BaseUrl/SHA256SUMS.txt" -OutFile $SumsPath

  $ExpectedLine = Get-Content $SumsPath | Where-Object { $_ -match "^[0-9a-fA-F]{64}\s+\*?$([regex]::Escape($Archive))$" } | Select-Object -First 1
  if (-not $ExpectedLine) { throw "Checksum entry for $Archive missing from SHA256SUMS.txt." }
  $Expected = ($ExpectedLine.Trim() -split "\s+")[0].ToLowerInvariant()
  $Actual = (Get-FileHash -Path $ArchivePath -Algorithm SHA256).Hash.ToLowerInvariant()
  if ($Actual -ne $Expected) {
    throw "SHA-256 mismatch for ${Archive}: expected $Expected, got $Actual"
  }
  Write-Host "SHA-256 verified ($Actual)"

  $ExtractDir = Join-Path $TmpDir "extract"
  Expand-Archive -Path $ArchivePath -DestinationPath $ExtractDir -Force

  # Preflight all three binaries in the extracted archive before touching $InstallDir.
  $Bins = @("zedc.exe", "zedi.exe", "zedsh.exe")
  $SrcRoot = Join-Path $ExtractDir "zedpl-$Version-$Target"
  $SrcBinDir = Join-Path $SrcRoot "bin"
  $SrcRtObj = Join-Path $SrcRoot "lib\zed\rt_shim.o"
  $SrcRtC = Join-Path $SrcRoot "share\zed\rt_shim.c"
  foreach ($Bin in $Bins) {
    $Src = Join-Path $SrcBinDir $Bin
    if (-not (Test-Path -Path $Src -PathType Leaf)) {
      throw "Expected binary missing from archive: $Bin"
    }
  }
  $HasRtObj = (Test-Path -Path $SrcRtObj -PathType Leaf) -and ((Get-Item $SrcRtObj).Length -gt 0)
  $HasRtC = (Test-Path -Path $SrcRtC -PathType Leaf) -and ((Get-Item $SrcRtC).Length -gt 0)
  if ($env:ZED_REQUIRE_RT_SHIM -eq "1" -and (-not $HasRtObj -or -not $HasRtC)) {
    throw "Expected runtime shim files (lib\zed\rt_shim.o, share\zed\rt_shim.c) missing from archive."
  }

  $TrimmedInstallDir = $InstallDir.TrimEnd('\', '/')
  $InstallLeaf = Split-Path -Path $TrimmedInstallDir -Leaf
  if ([string]::Equals($InstallLeaf, "bin", [System.StringComparison]::OrdinalIgnoreCase)) {
    $PrefixDir = Split-Path -Path $TrimmedInstallDir -Parent
  } else {
    $PrefixDir = $TrimmedInstallDir
  }
  $RtLibDir = Join-Path $PrefixDir "lib\zed"
  $RtShareDir = Join-Path $PrefixDir "share\zed"

  New-Item -ItemType Directory -Path $InstallDir -Force | Out-Null
  $StageDir = Join-Path $InstallDir (".zedpl-stage-" + [System.Guid]::NewGuid().ToString("N"))
  $BackupDir = Join-Path $StageDir "backup"
  New-Item -ItemType Directory -Path $StageDir -Force | Out-Null
  New-Item -ItemType Directory -Path $BackupDir -Force | Out-Null

  foreach ($Bin in $Bins) {
    Copy-Item -Path (Join-Path $SrcBinDir $Bin) -Destination (Join-Path $StageDir $Bin) -Force
  }
  if ($HasRtObj) {
    Copy-Item -Path $SrcRtObj -Destination (Join-Path $StageDir "rt_shim.o") -Force
  }
  if ($HasRtC) {
    Copy-Item -Path $SrcRtC -Destination (Join-Path $StageDir "rt_shim.c") -Force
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
    if ($Bin -eq "zedc.exe") {
      $ZedcVerOut = $VerOut
    }
  }

  # Rollback-safe swap: back up existing binaries first, then move staged binaries and runtime shims into place.
  $BackedUp = @()
  $BackedUpRt = @()
  $RtSwaps = @()
  if ($HasRtObj) {
    $RtSwaps += @{ Name = "rt_shim.o"; Dir = $RtLibDir; Dest = (Join-Path $RtLibDir "rt_shim.o") }
  }
  if ($HasRtC) {
    $RtSwaps += @{ Name = "rt_shim.c"; Dir = $RtShareDir; Dest = (Join-Path $RtShareDir "rt_shim.c") }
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
    foreach ($Bin in $Bins) {
      Move-Item -Path (Join-Path $StageDir $Bin) -Destination (Join-Path $InstallDir $Bin) -Force
    }
    foreach ($Rt in $RtSwaps) {
      Move-Item -Path (Join-Path $StageDir $Rt.Name) -Destination $Rt.Dest -Force
    }
  } catch {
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
    foreach ($Bin in $BackedUp) {
      $BackupPath = Join-Path $BackupDir $Bin
      if (Test-Path -Path $BackupPath -PathType Leaf) {
        Move-Item -Path $BackupPath -Destination (Join-Path $InstallDir $Bin) -Force -ErrorAction SilentlyContinue
      }
    }
    foreach ($Rt in $BackedUpRt) {
      $BackupPath = Join-Path $BackupDir $Rt.Name
      if (Test-Path -Path $BackupPath -PathType Leaf) {
        Move-Item -Path $BackupPath -Destination $Rt.Dest -Force -ErrorAction SilentlyContinue
      }
    }
    throw
  }

  Remove-Item -Path $StageDir -Recurse -Force -ErrorAction SilentlyContinue
  $StageDir = $null

  $EnvKey = [Microsoft.Win32.Registry]::CurrentUser.CreateSubKey("Environment")
  try {
    $HasPathValue = $EnvKey.GetValueNames() -contains "Path"
    $UserPath = if ($HasPathValue) {
      [string]$EnvKey.GetValue("Path", "", [Microsoft.Win32.RegistryValueOptions]::DoNotExpandEnvironmentNames)
    } else {
      ""
    }
    $NormalizedInstallDir = Normalize-PathEntry $InstallDir
    $ExpandedInstallDir = Normalize-PathEntry ([Environment]::ExpandEnvironmentVariables($InstallDir))
    $PathEntries = @()
    if ($UserPath) {
      $PathEntries = $UserPath -split ';' | Where-Object { -not [string]::IsNullOrWhiteSpace($_) }
    }
    $AlreadyInPath = $false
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

  Write-Host "Installed zedc.exe, zedi.exe, and zedsh.exe to $InstallDir"
  if ($ZedcVerOut) { Write-Host $ZedcVerOut }
} finally {
  if ($StageDir) {
    Remove-Item -Path $StageDir -Recurse -Force -ErrorAction SilentlyContinue
  }
  Remove-Item -Path $TmpDir -Recurse -Force -ErrorAction SilentlyContinue
}

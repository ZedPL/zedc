# ZedPL Universal Installer for Windows (https://zedpl.org/install.ps1)
# Installs zedc.exe, zedi.exe, and zedsh.exe with mandatory SHA-256 verification
# and pre-switch verification of all three binaries before atomic activation.
$ErrorActionPreference = "Stop"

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

  $ExpectedLine = Get-Content $SumsPath | Where-Object { $_ -match "\s+\*?$([regex]::Escape($Archive))$" } | Select-Object -First 1
  if (-not $ExpectedLine) { throw "Checksum entry for $Archive missing from SHA256SUMS.txt." }
  $Expected = ($ExpectedLine.Trim() -split "\s+")[0].ToLowerInvariant()
  $Actual = (Get-FileHash -Path $ArchivePath -Algorithm SHA256).Hash.ToLowerInvariant()
  if ($Actual -ne $Expected) {
    throw "SHA-256 mismatch for ${Archive}: expected $Expected, got $Actual"
  }
  Write-Host "SHA-256 verified ($Actual)"

  $ExtractDir = Join-Path $TmpDir "extract"
  Expand-Archive -Path $ArchivePath -DestinationPath $ExtractDir -Force

  $Bins = @("zedc.exe", "zedi.exe", "zedsh.exe")
  $SrcBinDir = Join-Path $ExtractDir "zedpl-$Version-$Target\bin"
  foreach ($Bin in $Bins) {
    $Src = Join-Path $SrcBinDir $Bin
    if (-not (Test-Path -Path $Src -PathType Leaf)) {
      throw "Expected binary missing from archive: $Bin"
    }
  }

  New-Item -ItemType Directory -Path $InstallDir -Force | Out-Null
  $StageDir = Join-Path $InstallDir (".zedpl-stage-" + [System.Guid]::NewGuid().ToString("N"))
  New-Item -ItemType Directory -Path $StageDir -Force | Out-Null

  foreach ($Bin in $Bins) {
    Copy-Item -Path (Join-Path $SrcBinDir $Bin) -Destination (Join-Path $StageDir $Bin) -Force
  }

  $ZedcVerOut = $null
  foreach ($Bin in $Bins) {
    $StagedBin = Join-Path $StageDir $Bin
    $global:LASTEXITCODE = 0
    $VerOut = & $StagedBin --version 2>&1
    if ($LASTEXITCODE -ne 0) {
      throw "Pre-install verification failed for $Bin --version (exit $LASTEXITCODE); active installation untouched."
    }
    if ($Bin -eq "zedc.exe") {
      $ZedcVerOut = $VerOut
    }
  }

  foreach ($Bin in $Bins) {
    Move-Item -Path (Join-Path $StageDir $Bin) -Destination (Join-Path $InstallDir $Bin) -Force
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
    $NormalizedInstallDir = $InstallDir.Trim().Trim('"').Trim().Replace('/', '\').TrimEnd('\')
    $ExpandedInstallDir = [Environment]::ExpandEnvironmentVariables($InstallDir).Trim().Trim('"').Trim().Replace('/', '\').TrimEnd('\')
    $PathEntries = @()
    if ($UserPath) {
      $PathEntries = $UserPath -split ';' | Where-Object { $_.Trim() -ne "" }
    }
    $AlreadyInPath = $false
    foreach ($RawEntry in $PathEntries) {
      $TrimmedEntry = $RawEntry.Trim().Trim('"').Trim().Replace('/', '\').TrimEnd('\')
      $ExpandedEntry = [Environment]::ExpandEnvironmentVariables($RawEntry).Trim().Trim('"').Trim().Replace('/', '\').TrimEnd('\')
      if (
        [string]::Equals($TrimmedEntry, $NormalizedInstallDir, [System.StringComparison]::OrdinalIgnoreCase) -or
        [string]::Equals($ExpandedEntry, $ExpandedInstallDir, [System.StringComparison]::OrdinalIgnoreCase)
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
      $NewPath = if ($UserPath) { "$UserPath;$InstallDir" } else { $InstallDir }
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

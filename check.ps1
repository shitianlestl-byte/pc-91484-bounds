param([switch]$Compare)
$ErrorActionPreference = 'Stop'
$root = $PSScriptRoot
if ($Compare) {
    python -X utf8 -u (Join-Path $root 'region.py') --compare
} else {
    python -X utf8 -u (Join-Path $root 'region.py')
}
if ($LASTEXITCODE -ne 0) { throw 'Control generation failed' }
Add-Type -Path (Join-Path $root 'Check.cs') -CompilerOptions '/optimize+', '/checked+'
[Check91484]::Run((Join-Path $root 'generated/controls-center.bin'), 1, 5)
[Check91484]::Run((Join-Path $root 'generated/controls-region.bin'), 66, 5)

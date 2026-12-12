[CmdletBinding()]
param(
    [ValidateSet('all','quick','allocations','reverse','lean')]
    [string]$Part = 'all',
    [string]$Distribution = 'Ubuntu',
    [string]$LeanExe,
    [switch]$History
)
$ErrorActionPreference = 'Stop'
$Root = Split-Path -Parent $PSScriptRoot
if ($LeanExe -and (Test-Path -LiteralPath $LeanExe -PathType Leaf)) {
    $LeanExe = (Resolve-Path -LiteralPath $LeanExe).Path
}
Push-Location -LiteralPath $Root
try {
    if ($Part -ne 'lean') {
        python -B -u triples/verify.py --part $Part
        if ($LASTEXITCODE -ne 0) { throw 'Python verification failed' }
    }
    if ($Part -in @('all','lean') -or $History) {
        $Options = @()
        if ($History) { $Options += '--history' }
        if ($LeanExe) {
            python -B -u triples/verify_lean.py --lean $LeanExe @Options
        } else {
            wsl.exe -d $Distribution --cd $Root -- bash ./triples/verify_lean.sh @Options
        }
        if ($LASTEXITCODE -ne 0) { throw 'Lean verification failed' }
    }
} finally {
    Pop-Location
}

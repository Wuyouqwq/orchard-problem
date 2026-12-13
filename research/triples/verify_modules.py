"""Lean 4.36 verifier shared by the independent research modules."""
import argparse
from contextlib import nullcontext
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def verify(description, modules, scripts):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--lean", default="lean", help="path to Lean 4.36.0 executable")
    parser.add_argument("--build-dir", type=Path, help="keep modules in a new directory instead of a temporary directory")
    args = parser.parse_args()
    binary = str(Path(args.lean).resolve()) if Path(args.lean).is_file() else args.lean
    version = subprocess.check_output([binary, "--version"], encoding="utf-8")
    if "version 4.36.0," not in version:
        raise SystemExit("Expected Lean 4.36.0, got " + version)
    print(version.strip(), flush=True)
    if args.build_dir is not None:
        args.build_dir.mkdir(parents=True, exist_ok=False)
    context = (nullcontext(args.build_dir) if args.build_dir is not None
               else tempfile.TemporaryDirectory(prefix="orchard-check-"))
    with context as tmp:
        dest = Path(tmp).resolve()
        (dest / "triples").mkdir()
        env = dict(os.environ, LEAN_PATH=str(dest))
        for name in modules:
            source = Path("triples") / (name + ".lean")
            body = (ROOT / source).read_text(encoding="utf-8")
            code = re.sub(r"/-.*?-/|--[^\n]*", "", body, flags=re.S)
            if re.search(r"\b(sorry|admit|axiom|native_decide)\b", code):
                raise SystemExit(f"unexpected proof shortcut in {source}")
            run = subprocess.run([binary, "-j1", "-o", str(dest / source.with_suffix(".olean")),
                                  str(source)], cwd=ROOT, env=env, encoding="utf-8",
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(run.stdout, end="", flush=True)
            run.check_returncode()
            names = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", run.stdout)
            if (len(names) + run.stdout.count("does not depend on any axioms")
                    != code.count("#print axioms") or not names):
                raise SystemExit(f"unexpected axiom output from {source}")
            for found in names:
                if not {a.strip() for a in found.split(",")} <= AXIOMS:
                    raise SystemExit(f"unexpected axioms in {source}: {found}")
            if "warning:" in run.stdout or "error:" in run.stdout:
                raise SystemExit(f"diagnostic in {source}")
    for script in scripts:
        subprocess.run([sys.executable, "-B", str(HERE / script)], cwd=ROOT, check=True)

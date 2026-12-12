"""Run the published Lean verification on a native Lean 4.36.0 installation.

The main list and the optional historical targets come from verify_lean.sh.
No prebuilt orchard modules are placed on the search path.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def modules(history):
    text = (ROOT / 'triples/verify_lean.sh').read_text(encoding='utf-8')
    parts = re.search(r'^main=\(([^)]+)\)', text, re.M).group(1).split()
    if not parts or len(set(parts)) != len(parts):
        raise ValueError('Expected a nonempty list of distinct main modules')
    for part in parts:
        name = 'triples/orchard_' + part
        yield name, name + '.lean', []
    if history:
        section = text.split('if ((history)); then', 1)[1]
        for line in re.findall(r'^  compile (orchard_[^\n]+)', section, re.M):
            name, source, *options = line.split()
            yield name, source, options
        for part in re.search(r'for part in ([\d ]+); do', section).group(1).split():
            name = 'triples/orchard_' + part
            yield name, name + '.lean', []


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default='lean', help='Lean 4.36.0 executable')
    parser.add_argument('--history', action='store_true')
    args = parser.parse_args()
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8')
    lean = str(Path(args.lean).resolve()) if Path(args.lean).is_file() else args.lean
    targets = list(modules(args.history))
    if args.history and len(targets) != len(list(modules(False))) + 9:
        raise ValueError('Incomplete history list')
    with TemporaryDirectory(prefix='orchard-lean-', dir=ROOT) as folder:
        build = Path(folder)
        (build / 'triples').mkdir()
        env = dict(os.environ, LEAN_PATH=folder)
        version = subprocess.check_output([lean, '--version'], cwd=ROOT, env=env,
                                          encoding='utf-8').strip()
        print(version)
        if 'version 4.36.0,' not in version:
            raise ValueError('Expected Lean 4.36.0')
        for name, source, options in targets:
            print(f'\nChecking {source}', flush=True)
            target = build / (name + '.olean')
            result = subprocess.run([lean, '-j1', *options, '-o', str(target), source],
                                    cwd=ROOT, env=env, encoding='utf-8', errors='replace',
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(result.stdout, end='')
            result.check_returncode()
            if not target.is_file() or re.search(
                    r'sorryAx|Lean\.ofReduce|declaration uses .sorry.|error:', result.stdout):
                raise RuntimeError(f'Failed verification of {source}')
            print(f'PASS {source}', flush=True)
        print(f'PASS from source. Files {len(targets)}. History {args.history}.')


if __name__ == '__main__':
    main()

"""Reproduce the main conditional certificate. Standard Python plus NumPy and SciPy.

Quick verifies the numerical tables but skips the underlying allocations.
With no options this also regenerates all hulls and runs the independent flows.
Only the per-size audit reports are refreshed in place.
"""
import argparse
import csv
from fractions import Fraction
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

ROOT = Path(__file__).resolve().parent
os.environ.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MKL_NUM_THREADS='1',
                  NUMEXPR_NUM_THREADS='1')


def run(name, *args):
    print(f'\nChecking {name}',*args,flush=True)
    start=monotonic()
    subprocess.run([sys.executable, '-B', '-u', name+'.py', *args], cwd=ROOT, check=True)
    print(f'PASS {name} in {monotonic()-start:.1f}s', flush=True)


def allocations():
    checks=[('check_six','curves282.csv'), ('check_chains','curves_chains.csv'),
            ('check_mesh_profiles','curves_mesh.csv')]
    with TemporaryDirectory(prefix='orchard-',dir=ROOT) as d:
        for name,file in checks:
            target=Path(d)/file
            run(name,'--output',str(target))
            # The generated CSV uses a fixed encoding and LF endings.
            if target.read_bytes() != (ROOT/file).read_bytes():
                raise ArithmeticError(f'{name} did not reproduce {file}')
            print(file,sha256(target.read_bytes()).hexdigest(),flush=True)
    run('check_rates220')
    run('check_rates21')
    run('check_ranked')
    run('check_price_24')
    run('check_contact')
    run('check_contact_caps')
    run('five_labels')
    run('fan_labels_costs')


def reverse():
    run('fan_labels_audit')
    run('five_labels', '--reverse')
    for name in ['audit_mesh_profiles','audit_chain_profiles','audit_range','audit_rates220','audit_rates21','audit_ranked']:
        run(name)


def stitch():
    integers=[]
    records=0
    comparisons=0
    from audit_fibre import audit
    fibre={n:(count,extra) for n,count,extra in audit()}
    from verify_75 import transitions
    path=transitions()
    for name,start,stop in [('every-path-n.csv',75,79),
                            ('every-curve-n.csv',80,89),
                            ('every-close-n.csv',90,119),
                            ('every-fan-n.csv',120,179),
                            ('every-five-n.csv',180,191),
                            ('every-blend-n.csv',192,203),
                            ('every-tile-n.csv',204,206),
                            ('every-slice-n.csv',207,209),
                            ('every-scale-n.csv',210,260),
                            ('every-credit-n.csv',261,266),
                            ('every-mesh-n.csv',267,269),
                            ('every-chain-n.csv',270,281),('every-n.csv',282,1399)]:
        with (ROOT/name).open(encoding='ascii',newline='') as f:
            rows=list(csv.DictReader(f))
        if [int(r['n']) for r in rows] != list(range(start,stop+1)):
            raise ArithmeticError(f'incomplete interval in {name}')
        for r in rows:
            if r['result']!='PASS' or Fraction(r.get('minimum_demand',r.get('min_demand')))<=0:
                raise ArithmeticError((name,r))
            integers.append(int(r['n']))
            count=int(r.get('cases',r.get('largest_size_cases')))
            if name=='every-path-n.csv':
                expected,middle,extra=path[integers[-1]]
                if count!=expected or int(r['cap'])+1!=expected:
                    raise ArithmeticError(('wrong transition to class bounds',r))
                count+=middle+extra
            if name=='every-curve-n.csv':
                expected,extra=fibre[integers[-1]]
                if count!=expected or int(r['cap'])+1!=expected:
                    raise ArithmeticError(('wrong transition to angular cases',r))
                count+=extra
            records+=count
            comparisons+=int(r.get('quadratics',r.get('comparisons')))
    if integers!=list(range(75,1400)):
        raise ArithmeticError('gap or duplicate')
    print('PASS every integer',min(integers),max(integers),len(integers),'sizes,',
          records,'size cases,',comparisons,'positive quadratics')
    print('The infinite tail and numerical theorem are checked separately by Lean.')


def quick():
    for name in ['check_determinant','check_corners6','check_paired','audit_stars','audit_geometry','audit_augment',
                 'check_pentagon','audit_pentagon','check_ring','check_ring_rates','check_short_rates',
                 'check_exposed','audit_exposed','audit_twins','check_flanks','audit_flanks','check_relays','audit_relays','check_edges','audit_edges','check_far_edge','audit_far_edge','check_price_38','audit_fold',
                 'check_chain_caps','audit_chain_caps','audit_near_scan',
                 'check_components','audit_components','chain_data',
                 'check_mesh_range','check_chain_range','check_all']:
        run(name)
    run('verify_75','--skip-flows')
    run('verify_80','--skip-flows')
    run('verify_90','--skip-flows')
    run('verify_120','--skip-flows')
    run('verify_180','--skip-flows')
    run('verify_192')
    run('verify_204','--skip-flows')
    run('verify_207','--skip-flows')
    run('chain_data','--scale')
    run('check_mesh_range','--scale')
    run('audit_chain_range','--scale')
    run('chain_data','--credit')
    run('check_mesh_range','--credit')
    run('audit_chain_range','--credit')
    run('chain_data','--mesh')
    run('audit_chain_range','--mesh')
    run('audit_chain_range')
    run('audit_every_n')
    stitch()


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--part',choices=('quick','allocations','reverse','all'),default='all')
    part=parser.parse_args().part
    import numpy
    import scipy
    print('Python',sys.version.split()[0],'numpy',numpy.__version__,'scipy',scipy.__version__)
    for group in (quick,allocations,reverse):
        if part in ('all',group.__name__):
            group()
    print('PASS requested checks',part,flush=True)

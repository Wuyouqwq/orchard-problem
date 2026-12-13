"""Check the 210..212 extension without rebuilding any earlier interval.

This reads the previous profile certificates. It does not re-prove the Lean
dependencies, rebuild the old allocation tables or refresh any CSV in place.
"""
from collections import Counter
import os
import sys

for key in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[key]='1'

from verify import run, stitch
import audit_augment
import audit_chain_range
import audit_fold
import check_mesh_range


def verify_extension():
    if not __debug__:
        raise ValueError("verification requires assertions")
    run('check_far_edge')
    run('audit_far_edge')
    run('check_price_38')
    run('chain_data','--scale')
    check_mesh_range.main(scale=True,only_210=True)
    audit_chain_range.inspect_all(scale=True,only_210=True)
    minima = {key:(10**30,) for key in ('price','gap','orbit','reinsertion','endpoint')}
    counts = Counter()
    for n in range(210,213):
        for k in range(4,n-156):
            audit_augment.check(n,k,counts,minima)
    print('translations and reinsertion',dict(counts))
    for key, result in minima.items():
        print('least',key,*result)
    audit_fold.models(early=True,only_210=True)
    print('Checking continuity of saved records only')
    stitch()


if __name__ == '__main__':
    print('Python',sys.version.split()[0])
    verify_extension()
    print('PASS local checks at 210, 211, 212')

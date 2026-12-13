"""Double-flank credits and actual side requests for the 222 and 228 covers.

Amounts below use sixteenths of one half unit in the mean, except where
the sum is explicitly used. No point or line configurations are searched.
"""
from itertools import product
from collections import Counter
from check_282_cap import require


def funds(paired=False):
    # At v the six rays are a,w,t,e,u,b. The sending block at a is
    # full. The far sides of vb and vu continue to t and w respectively.
    s=6
    rate=30
    credit=12
    charge=6 if paired else 2
    cases=Counter()
    for g,send in product((0,1),repeat=2):
        if send and not g:continue
        for opposing in range(1+(not g)):
            if not send:
                # When u is G a flag on vu cannot have a conflict
                # here. When D, u can send one proposal rejected at e.
                require(2*s-opposing*s>=charge)
                cases['unused second end']+=1
                continue
            # Both b and u are G. No double is possible on the two
            # incident flags. Charge the maximum of two directions.
            for x,y in product((0,1),repeat=2):
                if not (x and y):
                    # In the sum allow a simultaneous middle credit
                    # worth 1/2 in addition to the rejection credit.
                    require(2*rate-2*credit-8>=2*(2*charge))
                    cases['inactive']+=1
                    continue
                # The two conflicts force the same fourth apex across
                # bu. Both singleton ends there can each have one primary.
                for primaries in product((0,1),repeat=2):
                    for used in (0,1):
                        spare=[2*s-v*s for v in primaries]
                        spare[used]-=s
                        if paired:
                            # The two reverse tokens cut at b/H and u/H'.
                            # In each case count only the path on the D side.
                            for l,r in product((3,4),repeat=2):
                                new=sum(72-16*d for d in (l,r))
                                require(2*sum(spare)+new>=4*charge)
                                cases['other side']+=1
                        else:require(sum(spare)>=2*charge)
                        require(min(spare)>=0)
                        cases['opposite middle']+=1
    return cases


def failures(paired=False):
    # Work with actual requests. Keep the largest total across the
    # choices separately on every failed sector.
    R,drop,G,B,Q0,beta,c=194,10,138,87,36,62,33
    if paired:R,drop,G,B,Q0,beta,c=190,14,138,85,28,66,31
    double=(3*(R-G)+beta)//2-c
    require(double+c==(3*(R-G)+beta)//2)
    total=Counter()
    least=None
    for f in product((0,1),repeat=6):
        if sum(f)<2:continue
        for x in product((0,1),repeat=6):
            allowed=[i for i in range(6) if not
                     (f[i-1] or f[i] or x[i-1] or x[i] or x[(i+1)%6])]
            g=len(allowed)
            require(g<=3)
            cost=(48,74,124,G)[g] if any(x) else (G if g==3 else 124)
            for i,failed in enumerate(f):
                if not failed:continue
                opts=[]
                for j,d in ((i,-1),((i+1)%6,1)):
                    ext=(j+d)%6
                    choices=[0]
                    if not f[(i+d)%6]:
                        if x[j]:
                            choices.append(Q0 if x[ext] else B)
                        elif x[ext] and not f[(i+2*d)%6]:
                            choices.append(double if f[(i+3*d)%6] else c)
                    opts.append(choices)
                amounts=[]
                for l,r in product(*opts):
                    off=x[i]+x[(i+1)%6]
                    used=bool(l)+bool(r)
                    extra=(2-used)*(beta//2)
                    if off==0 and used<2:extra=max(extra,(3-used)*drop)
                    if off==1 and not (r if x[i] else l):extra+=drop
                    if off==2 and l==r==B:extra-=12 if paired else 4
                    amounts.append(l+r+extra)
                    total['choices']+=1
                cost+=max(amounts)
            require(cost<=R*sum(f),f,x,cost)
            least=min(least,R*sum(f)-cost) if least is not None else R*sum(f)-cost
            total['masks']+=1
    return total,least


if __name__=='__main__':
    print('double flank',dict(funds()))
    print('new double flank',dict(funds(True)))
    totals,margin=failures(True)
    print('new multiple failures',dict(totals),'least spare in sixteenths',margin)
    totals,margin=failures()
    print('multiple failures',dict(totals),'least spare in sixteenths',margin)

"""Independent population checks for the folded-pencil comparison.

Only integer cardinalities and costs are used. No real arrangements,
orders of an arrangement or matroids are generated.
"""
from collections import Counter
from fractions import Fraction as Q

if not __debug__:
    raise ValueError('verification requires assertions')


def price(m,early):
    if not early:return max(1125,13*m-1113)
    return 1128 if m==172 else max(1095,16*m-1616)


def models(early=False,only_210=False):
    stats=Counter()
    slack=(10**30,)
    for n in (range(210,213) if only_210 else range(210,225) if early else range(225,228)):
        for u in range(120,186):
            k=n-u
            assert u*k-k*k-9*u-3*k+13>0
    for m in (range(157,166) if only_210 else range(157,177) if early else range(167,179)):
        cutoff=(97 if m<=165 else 100 if m<=167 else 101) if early else 102
        D=(cutoff-1)*(m-cutoff+1)-1
        R=price(m,early)
        for s in range(2*cutoff-3-m):
            # q is the repeated orbit. At least one of the two
            # populations is <= m-cutoff by pairing the rows.
            for p in range(1,m-s):
                q=m-s-p
                if q<=m-cutoff:continue
                pairs=min(p,q)
                cost=cutoff*pairs+max(0,q-p)**2+s*max(0,q-s)
                assert cost>D,(m,p,q,s)
                stats['two populations']+=1
            # Ordered by size, without committing to a choice of
            # odd-component pivot. Retain the actual smaller sizes.
            for c in range(6,(m-s)//3+1):
                for b in range(c,(m-s-c)//2+1):
                    a=m-b-c-s
                    stats['three populations']+=1
                    T=(b-2)*(c-2)
                    if T<=1764:continue
                    assert s<=c and a<=b+c and b>=45
                    assert cutoff*(a+b+c)>2*D
                    if a+b>(117 if early else 118):
                        assert b*max(0,a+b-c-s-((224 if early else 227)-m)-1)>446
                        continue
                    # A single edge, a transposition or a chain on
                    # these cosets. Two ends with no internal partner
                    # incur at most s times their respective sizes.
                    one=a*b+2*a*s
                    trans=max(2*(a*b+c*s),2*(a*c+b*s),2*(b*c+a*s))
                    chain=max((a+s)*(b+c),(b+s)*(a+c),(c+s)*(a+b))
                    N=max(one,trans,chain)//cutoff
                    assert N<=2*(a*b+c*s)//cutoff
                    if N<a:continue
                    # At most three adjacencies in the folded list,
                    # including the end-to-start adjacency.
                    G=N-b+2
                    assert G>0
                    # For T actual triples the other two families use
                    # >= 2 sqrt(T) paths. Compare at the upper bound on T.
                    gap=(2*R*G)**2-max(0,90*G-R)**2*T
                    assert gap>=0,(m,a,b,c,s,N,T)
                    slack=min(slack,(gap,m,a,b,c,s))
                    stats['folded bounds']+=1
    # Compare the explicit folded order at every possible mesh size.
    for N in range(6,(176*176//100 if early else 178*178//102)+1):
        pos=[(i//2 if i%2==0 else -(i+1)//2)%N for i in range(N)]
        assert len(set(pos))==N
        arcs=Counter(min((p-q)%N,(q-p)%N) for p,q in zip(pos,pos[1:]+pos[:1]))
        assert max(arcs.values())<=3
        stats['folded grids']+=1
    print('rank populations',210 if early else 225,dict(stats),'least squared slack',slack)


def peak(n,k,x,d,g):
    m=n-k
    y=m-x
    q=n-2*(n%3==0)
    cutoff=(97 if m<=165 else 100 if m<=167 else 101) if n<225 else 102
    assert (157<=m<=176 if n<225 else 167<=m<=178) and 0<y and x>=cutoff and g<=446
    assert all(l*(m-l)>d for l in range(m-cutoff+1,cutoff))
    # Compare the three possibilities for a large step. All smaller
    # classes here can be padded to h positions in the rank table.
    h=max(130,2*(m-cutoff)+3,m-(y+1)//2)
    assert 130<=h<=185 and (m-cutoff)+(m-(h+1)+3)<cutoff
    rho=Q(max(-((3675-414*h)//50),price(m,n<225)),15)
    # Work directly at each permitted original path count.
    U=k*(m-k+1)
    off=(x-2)*y
    T=max(U,U+(x-2*k-2)*y,off)
    best=max(i+min((2*(q-4)-i)//2,T-off) for i in range(min(T-U,2*(q-4))+1))
    limit=82*q-601 if n<213 else Q(165*q,2)-603 if n<216 else 84*q-621 if n<219 else 85*q-625 if n<222 else Q(173*q,2)-631 if n<225 else Q(175*q,2)-641
    left=limit-m*k-Q(9*T-best,8)
    assert left>=0 and Q(7,8)*Q(10,3)>1
    gap,b=min((m*(m-1)-T-(rho+8)*b-Q(10,3)*(left-9*b),b)
              for b in range(left//9+1))
    assert gap>0,(n,k,x,gap)
    return gap,b


if __name__=='__main__':
    models(True)
    models()

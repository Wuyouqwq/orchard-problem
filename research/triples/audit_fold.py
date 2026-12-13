"""Independent population checks for the folded-pencil comparison.

Only integer cardinalities and costs are used. No real arrangements,
orders of an arrangement or matroids are generated.
"""
from collections import Counter
from fractions import Fraction as Q

if not __debug__:
    raise ValueError('verification requires assertions')


def models():
    stats=Counter()
    slack=(10**30,)
    for n in range(225,228):
        for u in range(120,186):
            k=n-u
            assert u*k-k*k-9*u-3*k+13>0
    for m in range(167,179):
        D=101*(m-101)-1
        R=max(1125,13*m-1113)
        for s in range(201-m):
            # q is the repeated orbit. At least one of the two
            # populations is <= m-102 by pairing the rows.
            for p in range(1,m-s):
                q=m-s-p
                if q<=m-102:continue
                pairs=min(p,q)
                cost=102*pairs+max(0,q-p)**2+s*max(0,q-s)
                assert cost>D,(m,p,q,s)
                stats['two populations']+=1
            # Ordered by size, without committing to a choice of
            # odd-component pivot. Retain the actual smaller sizes.
            for c in range(6,(m-s)//3+1):
                for b in range(c,(m-s-c)//2+1):
                    a=m-b-c-s
                    stats['three populations']+=1
                    T=(b-2)*(c-2)
                    if T<=1800:continue
                    assert s<=c and a<=b+c and b>=45
                    assert 51*(a+b+c)>D
                    if a+b>118:
                        assert b*max(0,a+b-c-s-(227-m)-1)>446
                        continue
                    # A single edge, a transposition or a chain on
                    # these cosets. Two ends with no internal partner
                    # incur at most s times their respective sizes.
                    one=a*b+2*a*s
                    trans=max(2*(a*b+c*s),2*(a*c+b*s),2*(b*c+a*s))
                    chain=max((a+s)*(b+c),(b+s)*(a+c),(c+s)*(a+b))
                    N=max(one,trans,chain)//102
                    assert N<=(a*b+c*s)//51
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
    for N in range(6,178*178//102+1):
        pos=[(i//2 if i%2==0 else -(i+1)//2)%N for i in range(N)]
        assert len(set(pos))==N
        arcs=Counter(min((p-q)%N,(q-p)%N) for p,q in zip(pos,pos[1:]+pos[:1]))
        assert max(arcs.values())<=3
        stats['folded grids']+=1
    print('rank populations',dict(stats),'least squared slack',slack)


def peak(n,k,x,d,g):
    m=n-k
    y=m-x
    q=n-2*(n%3==0)
    assert 167<=m<=178 and 0<y and x>=102 and g<=446
    assert all(l*(m-l)>d for l in range(m-101,102))
    # Compare the three possibilities for a large step. All smaller
    # classes here can be padded to h positions in the rank table.
    h=max(2*(m-102)+3,m-(y+1)//2)
    assert 130<=h<=185 and (m-102)+(m-(h+1)+3)<102
    rho=Q(max(-((3675-414*h)//50),1125,13*m-1113),15)
    # Work directly at each permitted original path count.
    U=k*(m-k+1)
    off=(x-2)*y
    T=max(U,U+(x-2*k-2)*y,off)
    best=max(i+min((2*(q-4)-i)//2,T-off) for i in range(min(T-U,2*(q-4))+1))
    price=Q(175*q,2)-641
    left=price-m*k-Q(9*T-best,8)
    assert left>=0 and Q(7,8)*Q(10,3)>1
    gap,b=min((m*(m-1)-T-(rho+8)*b-Q(10,3)*(left-9*b),b)
              for b in range(left//9+1))
    assert gap>0,(n,k,x,gap)
    return gap,b


if __name__=='__main__':
    models()

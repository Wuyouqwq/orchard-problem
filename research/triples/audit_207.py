"""Independent checks of the additional estimates at sizes 207..209.

The variables are integer populations, path counts and prices only.
All comparisons use integer or exact rational arithmetic.
"""
from collections import Counter
from functools import cache
from fractions import Fraction as Q
from check_282_cap import require
from check_far_edge import account
from audit_far_edge import corners

def transfers():
    for h, values in [
        (Q(11),(384,312,264,168,288,-152,216,48,180,0,60,180,48,72,24,48,48,24,48)),
        (Q(31,2),(582,438,372,222,396,-260,234,48,261,72,78,279,48,108,33,48,48,24,48)),
    ]:
        account(h, separate=True)
        count, slack=corners(values, discount=36)
        R,G,T,U,K,F,beta,take,B,Q0=values[:10]
        require(16+G+T//2-R-Q0-F==beta+take-36)
        require(8*R+2*F==16*(19*h-36))
        require(4*(8*R+2*F)+24*R==16*(142*h-294))
        print("direct local choices",h,count,"least slack in sixteenths",slack)


@cache
def partitions(units, small, price, allowance, last):
    """Exact max-plus addition up to last paths, one unrestricted class."""
    other, full = [0], [0]
    for j in range(1,last+1):
        bound=min(2*j*j//3,units*j//15,price*j+allowance)
        tail=min(bound,max(small*j,(j*j+3)//2))
        other.append(max([tail]+[other[i]+other[j-i] for i in range(1,j)]))
        full.append(max([bound,other[j]]+[full[i]+other[j-i] for i in range(1,j)]))
    return full


def joint(n,a,Z,H,secondary):
    require(207<=n<=209 and 120<=a<=130)
    k=n-a
    q=n-2*(n%3==0)
    require(H==n*n-174*n+1268+173*(n-q))
    require(Z==n*n-3*a*k-4-(n-q))
    ell=(3890,3890,3890,3890,3890,3890,4090,4090,4250,4340,4470)[a-120]
    caps=partitions(975 if a<=125 else 1003,44,38,ell,240)
    if a<=124:
        c=Q(10,21)
        pay=secondary(k)
        mult=0
    else:
        c=Q(22,119)
        mult=8*(Q(12,7)-c)
        raw=82*q-601-a*k
        pay=mult*(raw+Q(q-4,8)-Q(9,8)*k*(a-k+1))/9
    # Beyond 240 paths use the price-four inequality by itself.
    upper=Z-(22+mult)*(len(caps))
    for j,value in enumerate(caps):
        w=min(value,Z-4*j)
        upper=max(upper,w-(18+mult)*j+c*(Z-w-4*j))
    require(upper+pay<H,"joint",n,a,upper,pay,H)
    return H-upper-pay


def initial(n,m):
    k=n-m
    q=n-2*(n%3==0)
    h=96 if m<166 else 94 if m<170 else 92
    E=2*(q-4)
    d=(h-1)*(m-h+1)-1 if m<=170 else m+m*k+E
    U=k*(m-k+1)
    gmax=min(E,(2*(d-m-U)+E)//3) if m<=170 else E
    return k,q,E,d,U,gmax


def support(n,m):
    # Replay arbitrary partitions instead of discarding zero-value classes.
    k,q,E,d,U,_=initial(n,m)
    T=d+1-m if m>=155 else U
    A=8*(82*q-601-m*k)-9*T+(min(E,T-U) if m>=155 else 0)
    B=(A+(E//2 if m<155 else 0))//72
    I=3*(m//2)*(m//2-31)+288
    rate=(414*m-3675+49)//50
    require(57*3>m and rate>15*24 and B>0)
    caps=partitions(rate,57,24,I,B)
    require(max(u-24*i for i,u in enumerate(caps))<=I,n,m,B)
    # At T=U moving S up by one costs at least 8, while z returns
    # only one and consumes one place. Above the cut, count S-z.
    require(Q(32*8,72)>1 and Q(32,72)<1 and 32*36>3*360)
    gap=72*(m*(m-1)-T-I)-32*A
    require(gap>0,n,m,T,B,rate,I,gap)
    return Q(gap,72),n,m,B


def populations():
    stats=Counter()
    slack=(10**30,)
    for m in range(155,165):
        D=95*(m-95)-1
        for s in range(189-m):
            for p in range(1,m-s):
                q=m-s-p
                if q<=m-96:continue
                pairs=min(p,q)
                cost=96*pairs+max(0,q-p)**2+s*max(0,q-s)
                require(cost>D,m,p,q,s)
                stats['two populations']+=1
            for c in range(3,(m-s)//3+1):
                for b in range(c,(m-s-c)//2+1):
                    a=m-b-c-s
                    stats['three populations']+=1
                    T=(b-2)*(c-2)
                    if T<=1764:continue
                    require(s<=c and a<=b+c and b>=45 and b+c>=89)
                    require(96*(a+b+c)>2*D)
                    if a+b>110:
                        require(b*max(0,a+b-c-s-(209-m)-1)>410)
                        continue
                    one=a*b+2*a*s
                    trans=max(2*(a*b+c*s),2*(a*c+b*s),2*(b*c+a*s))
                    chain=max((a+s)*(b+c),(b+s)*(a+c),(c+s)*(a+b))
                    N=max(one,trans,chain)//96
                    require(N<=2*(a*b+c*s)//96)
                    if N<a:continue
                    G=N-b+2
                    require(G>0)
                    # j >= 2 sqrt(T) + T/G. Test both prices with the
                    # unrelaxed T and G. Each excess is convex in sqrt(T).
                    for price,I in ((73,0),(38,5100 if m<=161 else 5700)):
                        left=max(0,(6*G-price)*T-G*I)
                        gap=(2*price*G)**2*T-left**2
                        require(gap>=0,m,a,b,c,s,N,T,price)
                        slack=min(slack,(gap,m,a,b,c,s,price))
                    stats['folded bounds']+=1
    for N in range(6,164**2//96+1):
        pos=[(i//2 if i%2==0 else -(i+1)//2)%N for i in range(N)]
        require(len(set(pos))==N)
        diff=Counter(min((p-q)%N,(q-p)%N) for p,q in zip(pos,pos[1:]+pos[:1]))
        require(max(diff.values())<=3)
        stats['folded grids']+=1
    print("class populations",dict(stats),"least squared slack",slack)

@cache
def folded_total(m,last):
    # Arbitrary numbers of classes without a large complete pair.
    v=[0]
    for i in range(1,last+1):
        one=max(56*i,min((i*i+3)//2,73*i,38*i+(5100 if m<=161 else 5700)))
        v.append(max([one]+[v[j]+v[i-j] for j in range(1,i)]))
    for j,u in enumerate(v):
        require(u<=max(56*j+(2480 if m<=161 else 2770),129*j-16350))
    return [max(u,59*j+1700) for j,u in enumerate(v)]


def peak(n,m,x):
    k,q,E,d,U,g=initial(n,m)
    y=m-x
    require(m<=164 and 96<=x and 42<=y<=68 and g<=410)
    require(all(i*(m-i)>d for i in range(m-95,96)))
    h=max(130,2*m-189,m-(y+1)//2)
    pad=134 if m<=161 else 139
    require(h<=pad and m-96+m-(h+1)+3<96)
    require((414*pad-3675+49)//50<=73*15)
    for N in range(56,m//2+1):
        if N>y and y>2*(m-2*N):continue
        require(N<=68 and max(m-N,2*(m-2*N)+3)<=108)
        require(max(N//2,m-2*N)<=55)
    off=(x-2)*y
    T=max(off,U,U+(x-2*k-2)*y)
    # Optimize g+z directly over all g, then all original path counts.
    best=max(i+min((E-i)//2,T-off) for i in range(min(T-U,E)+1))
    left=82*q-601-m*k-Q(9*T-best,8)
    require(0<=left<9*300 and Q(7,8)*Q(10,3)>1)
    bounds=folded_total(m,300)
    gap,b=min((m*(m-1)-T-bounds[i]-8*i-Q(10,3)*(left-9*i),i)
              for i in range(left//9+1))
    require(gap>0,n,m,x,b,gap)
    return gap,n,m,x,b


def translations():
    least={key:(10**30,) for key in ('single','support','gap','middle','endpoint')}
    counts=Counter()

    def offer(tag,values):
        require(values[0]>0,tag,values)
        least[tag]=min(least[tag],values)
        counts[tag]+=1

    for n in range(207,210):
        for u in range(113,186):
            k=n-u
            offer('single',(u*k-k*k-9*u-3*k+13,n,u))
        for m in range(131,171):
            offer('support',support(n,m))
        for m in range(174,n):
            require(64*(n-m+4)<=15*(m-4))
        for m in range(155,174):
            k,q,E,d,U,g=initial(n,m)
            M=min(117-k,(m-9)//2)
            require(10<=k<=63 and d<(m-6)*(m-12) and g>=0 and 0<2*M<m-8)
            threshold=m-8-d//m-k-1
            offer('gap',(7*threshold-g,n,m,d,g))
            for x in range(M+1,m-8):
                if x*(m-x)>d or (x-2*k-2)*(m-x)>g:continue
                offer('middle',peak(n,m,x))
            for s in range(7):
                u=m-s
                l=k+s
                D=d-2*s*(m-2*s)
                V=(6*D+4*u*M)//(9*(u-M))
                require(0<V and 9*(u-M)*(V+1)>6*D+4*u*M)
                # Compare at every possible hole count, including both ends.
                for r in range(V+1):
                    value=u*l-l*l-9*u-3*l+13+r*(2*u-2*r-3*l-3)
                    offer('endpoint',(value,n,m,s,r,V))
    print("translation checks",dict(counts))
    require(counts['middle']==309 and counts['support']==120)
    for key,values in least.items():
        print("least",key,*values)


def check():
    import check_mesh_range
    import audit_chain_range
    transfers()
    check_mesh_range.main(scale=True,only_207=True)
    audit_chain_range.inspect_all(scale=True,slice_direct=joint)
    populations()
    translations()


if __name__=="__main__":
    check()

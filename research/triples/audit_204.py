"""Recheck the 204..206 comparison with integer column counts, independent
path partitions, all three populations and all allowed hole counts."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from audit_chain_range import read, must
from audit_207 import initial, partitions


def columns():
    v=defaultdict(int)
    for a,g,j,w in read('curves_mesh.csv'):
        if a<=75:v[a]=max(v[a],w-18*j)
    must(set(v)==set(range(42,76)))
    must(all(e<=69*(a-42)+24 for a,e in v.items()))
    # In contrast to the linear interpolation, retain each profile and
    # minimize the total number of repeated incidences at its actual sum.
    values={0:0}
    best=0
    for count in range(1,11):
        new={}
        for s,e in values.items():
            for a,fee in v.items():
                d,r=divmod(s+a,206)
                if d*((d-1)*206+2*r)<=9*count*(count-1):
                    new[s+a]=max(new.get(s+a,0),e+fee)
                    best=max(best,e+fee)
        values=new
    must(best<7623)
    # Eleven rows already force a weight parameter above 31.
    must(min(99*Q(a-31,a-9) for a in v)>31)
    print('at most ten rows, upper bound',best,'slack',7623-best)


@cache
def entries():
    prices=defaultdict(list)
    for a,r,p,I in read('contact_caps.csv'):
        must(min(p,I)>=0)
        prices[a,r].append((p,I))
    lines={(m,t):rest for m,t,*rest in read('contact_dual.csv')}
    must(len(lines)==36 and set(lines)=={(m,t) for m in range(120,128)
                                          for t in range(5-m%2)})
    return prices,lines


def parts(v):
    # Max-plus closure for arbitrary numbers of classes. This check
    # also allows unproductive chains and never splits at the largest.
    out=[0]
    for j in range(1,len(v)):
        out.append(max(v[i]+out[j-i] for i in range(1,j+1)))
    return out


def single(v,w):
    return [max(v[i]+w[j-i] for i in range(j+1)) for j in range(len(w))]


D=100000


@cache
def phases(m,t):
    caps,dual=entries()
    l,j1,a1,b1,c1,g1,j2,a2,b2,c2,g2,last=dual[m,t]
    must(0<=j1<=j2 and l>=0)
    if t==0:
        one,two=(m,109),(m+4,115)
    elif t==1:
        one,two=(max(116,m-8),45),(max(116,m-4),45)
    else:
        N=55 if t==2 else (m-int(t==3))//2
        one,two=(-N,0),(-N,1)
    def cap(key,i):
        return min(p*i+z for p,z in caps[key])
    def bound(i):
        return (i*i+3)//2 if i>=3 else 0
    def phase(low,high,a,b,c,g):
        must(0<=a<=D and b>=0 and 5*b<=12*l and 0<=c<=D and g>=0)
        must(3*(b+g)<=3*a+17*l and (36*D-26*c)<=21*(a+9*l-b-g))
        if low>high:return None
        v=[]
        for i in range(high+1):
            w,u=cap(one,i),cap(two,i)
            if t<2:
                z=41*i if t==1 else 0
                w,u=max(z,min(w,bound(i))),max(z,min(u,bound(i)))
            v.append((D-a)*w+b*u)
        if t>=2:
            r=51 if t==2 else 38
            rest=parts([(D-a+b)*min(bound(i),r*i) for i in range(high+1)])
            v=single(v,rest)
        else:
            v=parts(v)
        value,j=max((v[i]-(18*D+4*a+72*l)*i,i) for i in range(low,high+1))
        return a,b,c,g,value,j
    p=[phase(0,j1,a1,b1,c1,g1),phase(j1+1,j2,a2,b2,c2,g2),
       phase(j2+1,j2+1,D,0,last,0)]
    # For all larger j the last price has no positive coefficient.
    must(22*D+72*l>0)
    return l,[z for z in p if z is not None]


def joint(n,m,Z,H,secondary):
    must(204<=n<=206 and 109<=m<=127)
    k=n-m
    q=n-2*(n%3==0)
    must(H==n*n-174*n+1268+173*(n-q) and Z==n*n-3*m*k-4-(n-q))
    pay=secondary(k)
    must(21*pay<=max(10248,500*k-34000))
    if m<120:
        v=partitions(915,40,38,3170,270)
        upper=Z-22*len(v)
        for i,value in enumerate(v):
            w=min(value,Z-4*i)
            upper=max(upper,w-18*i+Q(10,21)*(Z-4*i-w))
        return H-upper-pay

    P=8*(82*q-601-m*k)+q-4-9*k*(m-k+1)
    slack=H
    for t in range(5-m%2):
        l,tests=phases(m,t)
        gap=Z-3*(m//2)*(m//2-1) if t==4 else 0
        # The same multiplier l is used in both cut systems. In the
        # inactive case optimize the number of residual directions.
        free=H-pay-Q(l*P,D)-max(0,Q(10,21)-Q(9*l,D))*Z
        must(free>0,n,m,t,free)
        slack=min(slack,free)
        for a,b,c,g,value,j in tests:
            tail=H-Q(value+l*P+(a-b)*Z-g*gap+c*pay,D)
            must(tail>0,'phase',n,m,t,j,tail)
            slack=min(slack,tail)
    return slack


def ranked(m):
    return (414*m-3675+49)//50


@cache
def support_parts(m,full,B):
    # A main pair of any possible order and arbitrary other classes.
    z=m//2
    tight=m==128 and not full
    I=3*z*(z-33)+(240 if tight else 270)
    cases={(0,ranked(m+4))}
    for N in range(12,z+1):
        if m==128 and full!=(N==64):continue
        size=max(m-N,min(m-8,2*(m-2*N)+3))
        if N<=(42 if tight else 55):
            must(size<=m-8)
            pair,other=(675 if tight else 885),ranked(max(130,m-4))
        elif tight:
            must(size<=87 and N<=63)
            pair,other=1013,765
        else:
            must(size<=(107 if m<=163 else 119) and N<=85)
            pair,other=(33*z-39)//2,(900 if m<=163 else 960)
        cases.add((pair,other))
    best=[0]*(B+1)
    for p,q in cases:
        pair=[min(2*i*i//3,p*i//15,30*i+I) for i in range(B+1)]
        tail=parts([min((i*i+3)//2,q*i//15,30*i+I) for i in range(B+1)])
        best=list(map(max,best,single(pair,tail)))
    return best


def money(P,E,t):
    # O+D+3R/2=t. Maximize the remainder by using as much R as
    # possible. D costs more per unit than O.
    R=min(Q(2*t,3),Q(E))
    return 10*P-85*R-90*(t-3*R/2)


def support(n,m,full):
    k,q,E,d,U,_=initial(n,m)
    Z=m*(m-1)-U+E//2
    P=4*(164*q-1202)-8*m*k+E//2-9*U
    t=d+1-m-U+E//2 if m>=153 else 0
    if full:
        must(m==128 and Z-3*64*63>=330)
        t=330
    must(t>=0)
    cash=money(P,E,t)
    B=cash//720
    must(B>0)
    v=support_parts(m,full,B)
    # At fixed path count the residual buys 3 directions per 72 units.
    # Raising W by one loses at least 170/3 units before this purchase.
    must(170*3>3*72)
    margin,b=min((Z-t-u-Q(cash-720*i,24),i) for i,u in enumerate(v))
    must(margin>0,'support',n,m,full,B,b,margin)
    return margin,n,m,full,B,b

def step(m):
    return 6875 if m<=157 else 6895 if m==158 else 7100 if m<=160 else 7300


def populations():
    stats=Counter()
    slack=(10**30,)
    for m in range(153,163):
        D=95*(m-95)-1
        for s in range(189-m):
            for p in range(1,m-s):
                q=m-s-p
                if q<=m-96:continue
                pairs=min(p,q)
                cost=96*pairs+max(0,q-p)**2+s*max(0,q-s)
                must(cost>D,m,p,q,s)
                stats['two populations']+=1
            for c in range(3,(m-s)//3+1):
                for b in range(c,(m-s-c)//2+1):
                    a=m-b-c-s
                    stats['three populations']+=1
                    T=(b-2)*(c-2)
                    if T<=1551:continue
                    must(s<=c and a<=b+c and b>=42 and b+c>=83)
                    must(96*(a+b+c)>2*D)
                    if a+b>108:
                        must(b*max(0,a+b-c-s-(206-m)-1)>404)
                        continue
                    one=a*b+2*a*s
                    trans=max(2*(a*b+c*s),2*(a*c+b*s),2*(b*c+a*s))
                    chain=max((a+s)*(b+c),(b+s)*(a+c),(c+s)*(a+b))
                    N=max(one,trans,chain)//96
                    must(N<=2*(a*b+c*s)//96)
                    if N<a:continue
                    G=N-b+4
                    must(G>0)
                    # At j >= 2 sqrt(T) + T/G the ratio is largest at
                    # the true upper endpoint T, since G is fixed.
                    price=step(m)
                    left=max(0,(600*G-price)*T)
                    gap=(2*price*G)**2*T-left**2
                    must(gap>=0,m,a,b,c,s,N,T,price)
                    slack=min(slack,(gap,m,a,b,c,s,price))
                    stats['folded bounds']+=1
    for N in range(6,162**2//96+1):
        pos=[(i//2 if i%2==0 else -(i+1)//2)%N for i in range(N)]
        must(len(set(pos))==N)
        diff=Counter(min((p-q)%N,(q-p)%N) for p,q in zip(pos,pos[1:]+pos[:1]))
        must(max(diff.values())<=3)
        stats['folded grids']+=1
    print("class populations",dict(stats),"least squared slack",slack)


def peak(n,m,x):
    k,q,E,d,U,g=initial(n,m)
    y=m-x
    must(153<=m<=162 and 96<=x and 42<=y<=66 and g<=404)
    must(all(i*(m-i)>d for i in range(m-95,96)))
    h=max(2*m-189,m-(y+1)//2)
    must(h<=135 and m-96+m-(h+1)+3<96 and 2*(m-h-1)<y)
    rate=max(step(m),6875 if h<=129 else 6895 if h==130 else 7100 if h==131 else 7300)
    if h!=130:
        must(100*ranked(max(130,h+4))<=15*rate)
    for N in range(56,m//2+1):
        if N>y and y>2*(m-2*N):continue
        must(N<=66 and max(m-N,2*(m-2*N)+3)<=107)
    must(all(100*min((i*i+3)//2,9306)<=rate*i for i in range(1,137)))
    low=(x-2)*y-U+E//2
    trace=(x-2*k-2)*y
    P=4*(164*q-1202)-8*m*k+E//2-9*U
    Z=m*(m-1)-U+E//2
    # R is even. At fixed R choose the least possible O+D,
    # putting the whole amount on O, then scan each path count.
    choices=[]
    for R in range(max(0,trace+trace%2),E+1,2):
        O=max(0,low-3*R//2)
        cash=10*P-85*R-90*O
        choices.append((cash,3*R//2+O,R))
    # After R reaches 2*low/3, larger R cannot increase the bound
    # because even the missing directions buy more than the loss.
    must(85*3>Q(3,2)*72 and 90*3>72)
    cash,t,R=max(choices,key=lambda v:v[0])
    must(cash>=0,n,m,x)
    def bound(i):
        return max(rate*i//100,60*i+1900)
    # Check the joint dominance rather than assuming a componentwise
    # maximum for the path count and the residual directions.
    must(all(cash+24*t>=cost+24*w for cost,w,_ in choices))
    gap,b=min((Z-t-bound(i)-Q(cash-720*i,24),i) for i in range(cash//720+1))
    must(gap>0,n,m,x,b,gap)
    return gap,n,m,x,b


def translations():
    least={key:(10**30,) for key in ('single','support','gap','middle','endpoint')}
    counts=Counter()

    def offer(tag,values):
        must(values[0]>0,tag,values)
        least[tag]=min(least[tag],values)
        counts[tag]+=1

    for n in range(204,207):
        for u in range(110,186):
            k=n-u
            offer('single',(u*k-k*k-9*u-3*k+13,n,u))
        for m in range(128,171):
            offer('support',support(n,m,False))
            if m==128:offer('support',support(n,m,True))
        for m in range(174,n):
            must(64*(n-m+4)<=15*(m-4))
        for m in range(153,174):
            k,q,E,d,U,g=initial(n,m)
            M=min(114-k,(m-9)//2)
            must(10<=k<=63 and d<(m-6)*(m-12) and g>=0 and 0<2*M<m-8)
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
                must(0<V and 9*(u-M)*(V+1)>6*D+4*u*M)
                # Compare at every possible hole count, including both ends.
                for r in range(V+1):
                    value=u*l-l*l-9*u-3*l+13+r*(2*u-2*r-3*l-3)
                    offer('endpoint',(value,n,m,s,r,V))
    print("translation checks",dict(counts))
    must(counts['middle']==241 and counts['support']==132)
    for key,values in least.items():
        print("least",key,*values)



def check():
    import check_mesh_range
    import audit_chain_range
    columns()
    check_mesh_range.main(scale=True,only_204=True)
    audit_chain_range.inspect_all(scale=True,slice_direct=joint,tile=True)
    populations()
    translations()


if __name__=="__main__":
    check()

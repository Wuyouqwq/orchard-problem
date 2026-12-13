"""Exact rational verification of 267..269 or, with --credit, 261..266, or --scale for 210..260."""
import argparse
from collections import Counter,defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import groupby
from check_chain_range import bound, H, top2

from check_318 import read_csv
from check_chain_caps import record,require

def coefficient(credit,n):
    if credit and n<=209:return 42
    if credit and n<=212:return 40
    if credit and n<=215:return 37
    if credit and n<=218:return 36
    if credit and n<=221:return 33
    if credit and n<=233:return 30
    if credit and n<=236:return 27
    if credit and n<=239:return 24
    if credit and n<=242:return 21
    if credit and n<=248:return 18
    if credit and n<=251:return 15
    if credit and n<=254:return 12
    if credit and n<=257:return 9
    return (6 if n<=263 else 3) if credit else 0


@cache
def profiles():
    pp=defaultdict(list)
    for a,g,j,w in read_csv('curves_mesh.csv'):
        require(g==0 and j>=0 and w>=0 and w%6==0)
        pp[a].append((j,w))
    require(set(pp)==set(range(42,161)))
    require(all(rows[0]==(0,0) for rows in pp.values()))
    return pp


@cache
def price(a,q,tax):
    return max(Q(100*w-q*j,100)-tax*max(0,j-a) for j,w in profiles()[a])


@cache
def removed(a,q,tax,twice):
    p=Q(q,100)
    cap=Q(twice,2)
    rows=profiles()[a]
    rate=max(Q(w,m) for m,w in rows if m)
    flat=max(w-(p+tax)*m for m,w in rows)+tax*cap
    return min(flat,max(tax,rate-p)*cap)


def loss(n,a,credit):
    delta=2*(n%3==0)
    Z=n*n-3*a*(n-a)-4-delta
    return 12*Z-7*(H(n,18)+215*delta+coefficient(credit,n)*(n-4-delta)-36*((n<=242)+(n<=239))-12*(n<=215)-21*(n<=212)-3*(n<=209))


def mixed(a,q,n,hi,credit):
    deficit=max(loss(b,a,credit) for b in range(n-1,hi+1))
    require(deficit>0)
    base=max(Q(100*w-q*j,100*(5*w+174*j)) for j,w in profiles()[a] if j)
    if n==226 and 131<=a<=132:
        r=Q((414*a-3675+49)//50,15)
        base=min(base,(r-Q(q,100))/(5*r+174))
    return deficit*base


def direct(n,a,mins,credit):
    k=n-a
    delta=2*(n%3==0)
    w=9*a+51
    J=87*(n-delta)-630
    Z=n*n-3*a*k-4-delta
    U=k*(a-k+1)
    cap=Q((9*J-8*a*k)*w-1080*a*(a-1),9*(w-120))-U
    require(w>=1000 and U>=0)
    require(all(5*y<=442*j for j,y in profiles()[a]))
    record(mins,'direct',H(n,18)+215*delta+coefficient(credit,n)*(n-4-delta)-Q(16*Z+20*max(0,cap),21),n,a)


# The constants rounded upward here are checked against *every* hull entry.
COSTS=(7404,7422,7439,7453,7474,7491,7507,7524)


def isolated(n,a,slack,mins):
    # Bound M-40j in each system, testing only the endpoints for all
    # classes except a possible class above 73.5 per chain.
    Z=n*n-3*a*(n-a)-4-2*(n%3==0)
    H=n*n-198*n+1472+394*(n%3==0)
    if n<=242:H=n*n-195*n+1424+388*(n%3==0)
    if n<=239:H=n*n-192*n+1376+382*(n%3==0)
    if n<=236:H=n*n-189*n+1364+376*(n%3==0)
    if n<=233:H=n*n-186*n+1352+370*(n%3==0)
    for size in range(129,a+1):
        l=n-size
        require(size*l-l*l-9*size-3*l+13>0)
    require(3*128-23<=5*Q(147,2) and 2*110<=3*Q(147,2))
    C=max((3*(a-8)**2+12)//4,3*(a//2)*(a//2-7))
    r=Q(3*a-(33 if a>=148 else 23),5)
    limit=2*H-Z-Q(17,7)*slack
    J=(Z-limit)//44
    high=max(Z-44*(J+1),67*J//2)
    for t in range(111,J+1):
        cap=min(C,r*t//1)
        high=max(high,cap-40*t,cap+2*(J-t)**2//3-40*J)
    record(mins,'isolated',Q(limit-high,2),n,a,J,high)


def ranked(n,a,slack,mins):
    # One distinguished class, then a sum of classes in the other models.
    from check_ranked import BONUS,rate15
    H=n*n-186*n+1352+370*(n%3==0)
    Z=n*n-3*a*(n-a)-4-2*(n%3==0)
    target=(21*H-10*Z-26*slack)/11
    J=(Z-target)//42
    worst=max(Z-42*(J+1),BONUS[a])
    for i in range(58,J-57):
        t=J-i
        first=min(2*i*i//3,rate15(a)*i//15)
        rest=min(2*t*t//3,rate15(a)*t//15,max(47*t,(t*t+3)//2))
        worst=max(worst,first+rest-38*J)
    record(mins,'ranked',11*(target-worst)/21,n,a,J,worst)


def joint(n,a,mins):
    from check_ranked import BONUS, BONUS32, rate15
    k=n-a
    q=n-2*(n%3==0)
    Z=n*n-3*a*k-4-(n-q)
    H=n*n-186*n+1352+185*(n-q)
    if n<=221:H=n*n-183*n+1340+182*(n-q)
    if n<=218:H=n*n-180*n+1328+179*(n-q)
    if n<=215:H=n*n-179*n+1312+178*(n-q)
    if n<=212:H=n*n-176*n+1279+175*(n-q)
    if n<=209:H=n*n-174*n+1268+173*(n-q)
    P=4*(164*q-1202 if n<=212 else 165*q-1206 if n<=215 else 168*q-1242 if n<=218 else 170*q-1250 if n<=221 else 173*q-1262)+q-4-8*a*k-9*k*(a-k+1)
    # Clear denominators at the three possible prices.
    if a<=(124 if n<=209 else 125 if n<=212 else 126 if n<=218 else 129 if n<=221 else 132):
        cash,part,total=21*H-10*Z-max(500*k-34000,10248),11,21
    elif a<=134:
        cash,part,total=1071*H-198*Z-182*P,873,1071
    else:
        cash,part,total=36*H-7*P,36,36
    p=38 if a<=134 else 32
    i0=p*3//2+1
    D=(cash-1)//part
    J=(Z-D-1)//(p+4)
    upper=max(a,130)
    if n<=209:
        from check_price_24 import EARLY
        allowance=EARLY[min(h for h in EARLY if h>=a)]
        r=975 if a<=125 else 1003
        worst=max(allowance,Z-42*(J+1))
        for i in range(i0,J-i0+1):
            t=J-i
            left=min(2*i*i//3,r*i//15)
            right=min(2*t*t//3,r*t//15,max(44*t,(t*t+3)//2))
            worst=max(worst,left+right-38*J)
        record(mins,'joint',Q(cash-part*worst,total),n,a,J,worst)
        return
    worst=max(4450 if a<130 else (BONUS if p==38 else BONUS32)[upper],Z-(p+4)*(J+1),(58-p)*J)
    def c(t):
        return min(2*t*t//3,rate15(upper)*t//15)
    def small(t):
        return min(c(t),max(44*t,(t*t+3)//2))
    for i in range(i0,J-i0+1):
        t=J-i
        left=small(i)+small(t)
        right=c(i)+min(c(t),49*t,max(38*t,(t*t+3)//2))
        worst=max(worst,max(left,right)-p*J)
    record(mins,'joint',Q(cash-part*worst,total),n,a,J,worst)


def secondary():
    # Positive secondary curves have 33..42 exterior points here.
    for a in range(42,52):
        require(price(a,1800,0)<=40*(a-9)-1296)
    for k in range(83,105):
        # Cauchy: at t>=17, (33^2-9k)t>24k.
        require(17*(33**2-9*k)>24*k)
        for t in range(17):
            S=min([42*t]+[(k*l*(l+1)+9*t*(t-1))//(2*l) for l in range(1,11)])
            require(S<33*t or 500*S-15876*t<=max(500*k-34000,10248))
    # If a largest complete pair is present, a second class
    # uses at most this many positions, or is itself a pair.
    for a in range(120,141):
        for m in range(45,a//2+1):
            r=max(2*(a-2*m)+3,a-m)
            require(3*r-23<=5*(58 if m<=50 else 49))
            require(m<=50 or max(m//2,a-2*m)<=38)


def scaled_direct(n,a,mins):
    if n<=224 and a<=(131 if n<=215 else 134 if n<=218 else 136 if n<=221 else 140):
        joint(n,a,mins)
        return
    q=n-2*(n%3==0)
    k=n-a
    w=9*a+(21 if a>=148 else 51) if n>=228 else (414*a-3675+49)//50+120
    net=4*((379*q-2776)//2)+q-4 if n<=257 else 9*(85*q-620)
    if n<=254:net=4*((377*q-2768)//2)+q-4
    if n<=248:net=4*(185*q-1370)+q-4
    if n<=245:net=4*((369*q-2736)//2)+q-4
    if n<=242:net=4*(183*q-1344)+q-4
    if n<=239:net=4*(182*q-1328)+q-4
    if n<=236:net=4*(179*q-1304)+q-4
    if n<=233:net=4*(177*q-1296)+q-4
    if n<=230:net=4*(175*q-1282)+q-4
    if n<=224:net=4*(173*q-1262)+q-4
    if n<=221:net=4*(170*q-1250)+q-4
    if n<=218:net=4*(168*q-1242)+q-4
    if n<=215:net=4*(165*q-1206)+q-4
    if n<=212:net=4*(164*q-1202)+q-4
    slack=Q((net-8*a*k)*w-1080*a*(a-1)-1080*(q-4)*(n<=215),9*(w-120))-k*(a-k+1)
    require(1000<=w<=1500)
    if a>=(132 if n<=215 else 135 if n<=218 else 137 if n<=221 else 141 if n<=224 else 142 if n<=227 else 143 if n<=230 else 145 if n<=233 else 147 if n<=236 else 150 if n<=242 else 151 if n<=248 else 155 if n<=251 else 154 if n<=254 else 156):
        record(mins,'payment',-slack,n,a)
        return
    if n<=245:
        require(Q(4*w-1800,5*(w-120))>=Q(1,2))
        (ranked if n<=227 else isolated)(n,a,slack,mins)
        return
    c=Q(COSTS[a-148],10000)
    require(all(w0-18*j<=c*(w0+4*j) for j,w0 in profiles()[a]))
    require(all(y<=23*j for size in range(42,50) for j,y in profiles()[size]))
    mu=Q(12,7) if n<=251 else Q(5,3)
    require(7000<=10000*c<=8000 and 3*(1-c)<=mu-c)
    require(Q(4*w-1800,5*(w-120))>=Q(1,3))
    Z=n*(n-1)-3*a*k+q-4
    record(mins,'direct',n*n-210*n+1520+209*(n-q)+3*(q-4)*((n<=257)+(n<=254)+(n<=251)+(n<=248))-c*Z-(mu-c)*slack,n,a)


def main(credit=False,scale=False,only_210=False,only_207=False,only_204=False):
    if only_207 or only_204:require(scale and not only_210 and not (only_207 and only_204))
    credit=credit or scale
    start,stop,pivot,xstop=(88,155,148,40) if scale else (90,160,154,42)
    counts,mins=Counter(),{}
    rows=read_csv("bands_tile.csv" if only_204 else "bands_slice.csv" if only_207 else "bands_scale.csv" if scale else "bands_credit.csv" if credit else "bands_mesh.csv")
    if only_210:
        require(scale)
        rows=[r for r in rows if r[0]==211]
    if scale and not only_204:secondary()
    for ref,last in (((205,206),) if only_204 else ((208,209),) if only_207 else ((211,212),(214,215),(217,218),(220,221),(223,224),(226,227),(229,230),(232,233),(235,236),(238,239),(241,242),(244,245),(247,248),(250,251),(253,254),(256,257),(259,260)) if scale else ((262,263),(265,266)) if credit else ((268,269),)):
        if only_210 and ref!=211:continue
        if scale:
            start,pivot=(76,109) if ref==205 else (76,120) if ref<=214 else (77,120) if ref<=223 else (80,133) if ref==226 else (84,136) if ref==229 else (86,143) if ref<=244 else (88,148)
            stop=127 if ref==205 else 130 if ref==208 else 131 if ref<=214 else 134 if ref==217 else 136 if ref==220 else 140 if ref==223 else 141 if ref==226 else 142 if ref==229 else 144 if ref==232 else 146 if ref==235 else 149 if ref<=241 else 150 if ref<=247 else 154 if ref==250 else 153 if ref==253 else 155
            xstop=42 if ref<=250 else 40
        covers=Counter()
        group=[r for r in rows if r[:2]==(ref,last)]
        for key,chunk in groupby(group,lambda r:r[:7]):
            n,hi,u,v,x0,x1,top=key
            counts['boxes']+=1
            require(33<=x0<=x1<=160 and 42<=top<=160)
            limits={}
            if u==0:
                require(v==0 and top==start-1)
                covers[0,33]+=1
            else:
                require(start<=u<=v<=stop and u*u>9*hi)
                for a in range(u,v+1):
                    limits[a]=0
                    for x in range(x0,x1+1):
                        covers[a,x]+=1
                        for actual in range(n-1,hi+1):
                            require(top>=min(a,x+9,top2(actual,a,scale)),key,actual,a,x)
                            limits[a]=max(limits[a],bound(actual,a,x,scale))
                            counts['residual comparisons']+=1
            edge=31000 if only_204 and not u else 0
            for row in chunk:
                _,_,_,_,_,_,_,left,right,q,reserve,tax=row
                require(0<=tax and 1800<=q<=2700 and reserve>=0)
                require(edge==left<right,key)
                edge=right
                counts['rows']+=1
                p=Q(q,100)
                bonus=coefficient(credit,n)*(n-4)-36*((n<=242)+(n<=239))-12*(n<=215)-21*(n<=212)-3*(n<=209)
                require((n-1)%3==0 and H(n-1,p)+2*(44+Q(19,2)*p)+coefficient(credit,n)*(n-7)-36*((n<=242)+(n<=239))-12*(n<=215)-21*(n<=212)-3*(n<=209)>=H(n,p)+bonus)
                if not u:
                    require(tax==reserve==0)
                for a,cnt in limits.items():
                    if removed(a,q,tax,cnt)>reserve:
                        require(x1<=42 and tax==0 and mixed(a,q,n,hi,credit)<=reserve,key,p,a)
                        counts['mixed reserves']+=1
                    else:
                        counts['regular reserves']+=1
                G=H(n,p)+bonus-reserve
                d=2*n-45-Q(19,2)*p
                record(mins,'demand',G,*row)
                require(d>0)
                c=Q(9*(u-9),u) if u else Q(9)
                shift=9 if u else 0
                l,r=Q(left,1000)-shift,Q(right,1000)-shift
                positive=False
                for a in range(42,top+1):
                    e=price(a,q,tax)
                    if e<=0:continue
                    positive=True
                    j=a-shift
                    f=(a-9)*e
                    require(j>r,row,a)
                    record(mins,'derivative',d*(j-r)**2-f,n,u,v,x0,x1,a,p,tax,r+shift)
                    t=max(l,min(r,G*j/(G+f/c)))
                    val=G*(j-t)**2-f*(n-u-t*t/c)
                    record(mins,'quadratic',val,n,u,v,x0,x1,a,p,tax,t+shift)
                    counts['profile comparisons']+=1
                if not positive:counts['zero rows']+=1
            require(edge>1000*shift and (Q(edge,1000)-shift)**2>=c*(hi-u),key)
        for a in range(pivot,stop+1):
            for x in range(33,xstop+1):
                covers[a,x]+=1
            for actual in range(ref-1,last+1):
                if only_204:
                    counts['delegated to contact check']+=1
                    continue
                if scale:scaled_direct(actual,a,mins)
                else:direct(actual,a,mins,credit)
                counts['direct tests']+=1
        if scale and not (only_207 or only_204):
            for actual in range(ref-1,last+1):
                for a in range(stop+1,157 if ref==211 else 161):
                    scaled_direct(actual,a,mins)
                    counts['payment tests']+=1
        expect={(a,x) for a in range(start,stop+1) for x in range(33,161)}|{(0,33)}
        require(set(covers)==expect and set(covers.values())=={1})
        print('range',ref-1,last,len(group),'rows',len(covers),'cases')
    require(len(rows)==counts['rows'])
    print('all mesh checks',dict(counts))
    for k,val in mins.items():print('least',k,*val)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--credit',action='store_true')
    group.add_argument('--scale',action='store_true')
    args=parser.parse_args()
    main(args.credit,args.scale)

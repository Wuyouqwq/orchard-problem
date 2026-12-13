"""Optional search for rational certificate rows. Only the integer checkers are authoritative."""
from collections import defaultdict
from functools import cache
import math
import csv
from pathlib import Path
import numpy as np
from check_318 import read_csv

PP=defaultdict(list)
for a,g,m,w in read_csv("curves_mesh.csv"):
    PP[a].append((m,w))


def budget(n):
    b=n-2*(n%3==0)
    if n<=212:return 164*b-1202
    if n<=215:return 165*b-1206
    if n<=218:return 168*b-1242
    if n<=221:return 170*b-1250
    if n<=224:return 173*b-1262
    if n<=230:return 175*b-1282
    if n<=233:return 177*b-1296
    if n<=236:return 179*b-1304
    if n<=239:return 182*b-1328
    if n<=242:return 183*b-1344
    if n<=245:return (369*b-2736)//2
    if n<=248:return 185*b-1370
    if n<=254:return (377*b-2768)//2
    if n<=257:return (379*b-2776)//2
    return 191*b-1394 if n<=260 else 193*b-1402


def second(n,a):
    return (budget(n)//2-a*(n-a)-162)//(a-9)


# Nonnegative prices for additional paths at the same pivot and on the same cubic.
def axes(fine=False):
    global q,tax,p,T,E
    upl=np.asarray([0,1,3,12,14] if fine else [0,1,3,14])
    q0=np.arange(1800,2691,2 if fine else 5)
    q=np.tile(q0,len(upl))
    tax=np.repeat(upl,len(q0))
    p=q.astype(float)/100
    T=np.asarray(sorted(PP))
    E=np.asarray([np.maximum.reduce([w-p*m-tax*max(0,m-a) for m,w in PP[a]]) for a in T]).T
    charge.cache_clear()
    cost.cache_clear()


@cache
def limits(a,x,N,HIGH):
    def calc(n):
        k=n-a
        phi=9*(k//x)+min(9,k%x)
        b=0 if x==33 else x
        mixed=max(0,a*k-k*(k-1))
        f=max(a*phi,(a-9)*b+9*phi,mixed+(a*k-mixed+x-9)//(x-8))
        return (budget(n)-2*a*k-2*f)//9
    return max(calc(n) for n in range(N-1,HIGH+1))


@cache
def charge(a,twice):
    lim=twice/2
    z=np.maximum.reduce([w-(p+tax)*m for m,w in PP[a]])+tax*lim
    rate=max(w/m for m,w in PP[a] if m)
    return np.minimum(z,lim*np.maximum(tax,rate-p))


@cache
def cost(a,l,r,N,HIGH):
    regular=charge(a,max(0,max(limits(a,x,N,HIGH) for x in range(l,r+1))))
    if r>42:
        return regular
    def value(n):
        delta=2*(n%3==0)
        Z=n*n-3*a*(n-a)-4-delta
        H=n*n-213*n+1532+212*delta+3*(n-4-delta)*((n<264)+(n<=257)+(n<=254)+(n<=251)+(n<=248)+(n<=242)+(n<=239)+(n<=236)+(n<=233)+(n<=221)+(n<=218))-36*((n<=242)+(n<=239))+(n-4-delta-12)*(n<=215)+(3*(n-4-delta)-21)*(n<=212)+(2*(n-4-delta)-3)*(n<=209)
        return 12*Z-7*H
    loss=max(value(n) for n in range(N-1,HIGH+1))
    mix=loss*np.maximum.reduce([(w-p*m)/(5*w+174*m) for m,w in PP[a] if m])
    if N==226 and 131<=a<=132:
        r=((414*a-3675+49)//50)/15
        mix=np.minimum(mix,loss*(r-p)/(5*r+174))
    return np.where(tax==0,np.minimum(regular,mix),regular)


def generate(N,HIGH,u,v,lx,rx):
    top=min(v,rx+9,max(second(n,a) for n in range(N-1,HIGH+1) for a in range(u,v+1))) if u else (75 if N<=214 else 76 if N<=223 else 79 if N==226 else 83 if N==229 else 85 if N<=244 else 87 if N<=259 else 89)
    top=max(42,top)
    cap=(T<=top)
    shift=9 if u else 0
    c=9*(u-9)/u if u else 9
    x=T[cap]-shift
    h=T[cap]-9
    reserve=np.ceil(np.maximum.reduce([cost(a,lx,rx,N,HIGH) for a in range(u,v+1)])-1.e-6) if u else 0*p
    G=N*N-42*N+254-(9.5*N-71)*p-reserve+3*(N-4)*((N<264)+(N<258)+(N<255)+(N<252)+(N<249)+(N<243)+(N<240)+(N<237)+(N<234)+(N<222)+(N<219))-36*((N<243)+(N<240))+(N-4-12)*(N<=215)+(3*(N-4)-21)*(N<=212)+(2*(N-4)-3)*(N<=209)
    D=2*N-45-9.5*p
    force=h[None,:]*E[:,cap]
    tlim=np.min(np.where(force>0,x[None,:]-np.sqrt(force / D[:,None]),1e5),axis=1)
    upper=G[:,None]+force/c
    rad=force*((N-u)*upper-G[:,None]*x[None,:]**2/c)
    at=(G[:,None]*x[None,:])/np.maximum(1e-6,upper)
    half=np.sqrt(np.maximum(rad,0))/np.maximum(1e-6,upper)
    l1=np.where((force>0)&(rad>=-1e-6),at-half,1e5)
    r1=np.where((force>0)&(rad>=-1e-6),at+half,-1e5)
    last=math.ceil((shift+math.sqrt(c*(HIGH-u)))*1000)
    rows=[]
    left=31000 if N==205 and not u else 0
    while left<last:
        L=left/1000-shift
        bounds=np.minimum(np.min(np.where(r1<L-1e-7,1e5,l1),axis=1),tlim)
        good=np.where((G>0)&((tax==0) if not u else True),bounds,-1e9)
        j=np.argmax(good)
        right=min(last,math.floor((good[j]-1e-7+shift)*1000))
        if right<=left:
            return None
        rows.append((N,HIGH,u,v,lx,rx,top,left,right,int(q[j]),int(reserve[j]),int(tax[j])))
        left=right
    return rows

def boxes(N,H):
    @cache
    def guess(u,v,l,r):
        return generate(N,H,u,v,l,r)

    def part(u,v,l,r):
        z=guess(u,v,l,r)
        if z:return [z]
        if l==r and u==v:
            raise RuntimeError((N,H,u,l))
        U=next((i for i in range(v,u-1,-1) if guess(u,i,l,r)),u-1)
        if U>=u:
            return [guess(u,U,l,r)]+part(U+1,v,l,r)
        R=next((i for i in range(r,l-1,-1) if guess(u,v,l,i)),l-1)
        if R>=l:
            return [guess(u,v,l,R)]+part(u,v,R+1,r)
        if v>u and (v-u>=5 or r-l<4):
            m=(u+v)//2
            return part(u,m,l,r)+part(m+1,v,l,r)
        m=(l+r)//2
        return part(u,v,l,m)+part(u,v,m+1,r)

    ans=[guess(0,0,33,160)]
    if N==205:ans+=part(76,108,33,42)+part(76,127,43,160)
    elif N==208:ans+=part(76,119,33,42)+part(76,130,43,160)
    elif N<=214:ans+=part(76,119,33,42)+part(76,131,43,160)
    elif N==217:ans+=part(77,119,33,42)+part(77,134,43,160)
    elif N==220:ans+=part(77,119,33,42)+part(77,136,43,160)
    elif N==223:ans+=part(77,119,33,42)+part(77,140,43,160)
    elif N==226:ans+=part(80,132,33,42)+part(80,141,43,160)
    elif N==229:ans+=part(84,135,33,42)+part(84,142,43,160)
    elif N<=244:ans+=part(86,142,33,42)+part(86,144 if N==232 else 146 if N==235 else 149 if N<=241 else 150,43,160)
    elif N<=250:ans+=part(88,147,33,42)+part(88,150 if N==247 else 154,43,160)
    elif N<=259:ans+=part(88,147,33,40)+part(88,153 if N==253 else 155,41,160)
    else:ans+=part(90,153,33,42)+part(90,160,43,160)
    print('frame',N,H,len(ans),sum(map(len,ans)),guess.cache_info(),flush=True)
    guess.cache_clear()
    cost.cache_clear()
    return ans


def main():
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--scale',action='store_true')
    group.add_argument('--slice',action='store_true')
    group.add_argument('--tile',action='store_true')
    args=parser.parse_args()
    scaled=args.scale or args.slice or args.tile
    frames=((211,212),(214,215),(217,218),(220,221),(223,224),(226,227),(229,230),(232,233),(235,236),(238,239),(241,242),(244,245),(247,248),(250,251),(253,254),(256,257),(259,260)) if scaled else ((262,263),(265,266))
    if args.tile:frames=((205,206),)
    if args.slice:frames=((208,209),)
    rows=[]
    axes(scaled)
    for frame in frames:
        if frame[0]==226:axes()
        rows.extend(row for box in boxes(*frame) for row in box)
    path=Path(__file__).with_name('bands_tile.csv' if args.tile else 'bands_slice.csv' if args.slice else 'bands_scale.csv' if scaled else 'bands_credit.csv')
    with path.open('w',newline='',encoding='ascii') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow("ref last largest_lo largest_hi x_lo x_hi other_cap t_lo_1000 t_hi_1000 price_100 reserve repeat".split())
        w.writerows(rows)
    print('total rows',len(rows))


if __name__=='__main__':
    main()

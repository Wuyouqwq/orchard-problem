"""Recheck size blocks within 204..281 without imports from other project files.

In particular this does not assume monotonicity in n, the transformed polynomial,
a particular division rounding convention, or the reference partition.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import groupby
from pathlib import Path
import csv
import re

ROOT=Path(__file__).resolve().parent
COUNT=Counter()
import argparse


def must(ok,*why):
    if not ok:raise ArithmeticError(why)


def read(name):
    with (ROOT/name).open(encoding="ascii") as file:
        return [tuple(map(int,s)) for i,s in enumerate(csv.reader(file)) if i]


def parse_lean(name):
    text=(ROOT/f"orchard_{name}_data.lean").read_text(encoding="utf-8")
    pre,post=text.split("def boxes : List Box := [")
    prof=[]
    for a,hull in re.findall(r"⟨(\d+), 0, \[(.*?)\]⟩",pre):
        prof.append((int(a),0,0,0))
        prof.extend((int(a),0,int(j),int(w)) for j,w in re.findall(r"\((\d+),(\d+)\)",hull))
    rows=[]
    for prefix,block in re.findall(r"⟨([\d,]+),\[([^\]]+)\]⟩",post):
        for suffix in re.findall(r"⟨([\d,]+)⟩",block):
            rows.append(tuple(map(int,(prefix+","+suffix).split(","))))
    return prof,rows


@cache
def phi(k,x):
    return min(9*h+max(0,k-h*x) for h in range(k+1))


def inspected(n,a,x):
    # Solve for the first integer total charge meeting each unrounded inequality.
    k=n-a
    cover=phi(k,x)
    missing=max(0,a*k-k*(k-1))
    payment=max(a*cover,missing)
    if x>33:payment=max(payment,(a-9)*x+9*cover)
    # At residual cost R a most generous number of alternative strips is R-missing.
    def allowed(R):return R+(x-9)*(R-missing)>=a*k
    if not allowed(payment):
        lo,hi=payment,a*k
        while hi-lo>1:
            mid=(lo+hi)//2
            if allowed(mid):hi=mid
            else:lo=mid
        payment=hi
    n0=n-2 if n%3==0 else n
    budget2=193*n0-1402-2*a*k
    if n<261:budget2-=2*(n0-4)
    if n<258:budget2-=Q(3,2)*(n0-4)
    if n<255:budget2-=n0-4
    if n<249:budget2-=Q(7,2)*(n0-4)
    if n<246:budget2-=Q(n0-4,2)
    if n<243:budget2-=Q(3,2)*(n0-4)-18
    if n<240:budget2-=n0-16
    if n<237:budget2-=3*(n0-8)
    if n<234:budget2-=2*(n0-4)
    if n<231:budget2-=2*(n0-7)
    if n<225:budget2-=2*(n0-10)
    if n<222:budget2-=3*(n0-4)
    if n<219:budget2-=2*(n0-4)
    if n<216:budget2-=3*(n0-12)
    if n<213:budget2-=n0-4
    cap=max(0,(budget2-2*payment)//9)
    must(9*(cap+1)+2*payment>budget2)
    if cap>0:must(9*cap+2*payment<=budget2)
    return budget2,cap


def prove(f,a,b,c,level=0):
    # a,b,c are the polynomial at the two ends and the midpoint, in that order.
    must(min(a,b,c)>0,'nonpositive value',f,a,b,c)
    d=4*c-a-b
    if d>0:
        COUNT['max depth']=max(level,COUNT['max depth'])
        return
    must(level<40,'subdivision too deep',f)
    prove(f,a,c,(3*a+6*c-b)/8,level+1)
    prove(f,c,b,(3*b+6*c-a)/8,level+1)


@cache
def direction_caps(n,a):
    # Relax each class separately and take the best partition for each
    # exact chain count. For 245 or more chains the pure count suffices.
    rate=3*a-(33 if a>=148 else 23)
    h=max(x for x in range(1,a+1)
          if x*(n-x)-(n-x)**2-9*x-3*(n-x)+13<=0)
    pair=max(3*x*(x-7) for x in range(1,a//2+1))
    best=[0]
    for j in range(1,245):
        row=(j*j+3)//2
        full=min(row,(3*h-23)*j//5)
        partial=min(row,(3*(a-8)**2+12)//4,rate*j//5)
        two=min(2*j*j//3,pair,rate*j//5)
        best.append(max([full,partial,two]+[best[j-i]+best[i] for i in range(1,j//2+1)]))
    return best


def inspect_all(mesh=False,credit=False,scale=False,only_210=False,slice_direct=None,save_slice=False,tile=False):
    piece=slice_direct is not None
    if tile:must(piece)
    if piece:must(scale and not only_210)
    if only_210:must(scale)
    credit=credit or scale
    mesh=mesh or credit
    label='tile' if tile else 'slice' if piece else 'scale' if scale else 'credit' if credit else 'mesh' if mesh else 'chain'
    tag='mesh' if mesh else 'chains'
    OUT=ROOT/f'every-{label}-n.csv'
    prof,rows=parse_lean(label)
    if credit:
        must(not prof)
        prof=parse_lean('mesh')[0]
    price_tag=label if credit else tag
    must(prof==read(f'curves_{tag}.csv') and rows==read(f'bands_{price_tag}.csv'))
    terms=defaultdict(list)
    for a,unused,j,w in prof:
        terms[a].append((j,w))
    must(set(terms)==set(range(42,161)))
    @cache
    def pay(a,price,tax):
        return max(100*w-price*j-100*tax*max(0,j-a) for j,w in terms[a])
    @cache
    def fits(a,price,tax,cap,money):
        if 100*tax*cap>200*money:return False
        ok1,ok2=True,True
        for j,w in terms[a]:
            gain=100*w-price*j
            if 2*gain+100*tax*(cap-2*j)>200*money:ok1=False
            if j and cap*gain>200*money*j:ok2=False
        return ok1 or ok2
    def area(t,n,u):
        return n-t*t/9-((u-t)**2/(u-9) if u else 0)

    info=[]
    @cache
    def at_eighteen(n,a):
        Z=a*(a-1)+(n-a)*(n-a-1)-a*(n-a)+n-4-2*(n%3==0)
        H=n*(n-1)-(n-4-2*(n%3==0))*((173 if n<210 else 175 if n<213 else 178 if n<216 else 179 if n<219 else 182 if n<222 else 185 if n<234 else 188 if n<237 else 191 if n<240 else 194 if n<243 else 197 if n<249 else 200 if n<252 else 203 if n<255 else 206 if n<258 else 209 if n<264 else 212) if credit else 215)+24*Q(11*11-7,4)-36*((n<243)+(n<240))-12*(n<216)-21*(n<213)-3*(n<210)
        return Z,H

    @cache
    def mixed(n,a,price,money):
        mu=Q(12,7)
        Z,H=at_eighteen(n,a)
        spare=mu*Z-H
        must(spare>=0)
        if n<228 and 131<=a<=132:
            r=Q(-((3675-414*a)//50),15)
            if (r-Q(price,100))*spare <= money*(mu*(r+4)-(r-18)):
                return True
        for j,w in terms[a]:
            if w*100<=j*price:continue
            ratio=(w-j*Q(price,100))/(mu*(w+4*j)-(w-18*j))
            if ratio*spare>money:return False
        return True

    def direct(n,a):
        Z,H=at_eighteen(n,a)
        k=n-a
        c=Q(16,21)
        for j,w in terms[a]:
            must(max(0,w-18*j)<=c*(w+4*j))
        J=87*(n-2*(n%3==0))-630
        U=a*k-2*(k*(k-1)//2)
        L=Q(3*a-23,5)+8
        remain=J-Q(8*a*k,9)-U-8*(a*(a-1)-U)/L
        # Coefficients of L_O and nu in the payment after removing b.
        d1=1-8/L
        d2=Q(4,5)-24/L
        must(min(d1,d2)>0)
        upper=c*Z+max(Q(0),remain)*max((Q(12,7)-c)/d1,(1-c)/d2)
        must(upper<H,'direct',n,a,upper,H)
        COUNT['direct bounds']+=1

    split_slack=[]

    @cache
    def ranked_caps(a):
        # Replay every partition of a chain budget by dynamic programming.
        # At most one constituent may be a large pair of complete orbits.
        d={141:5920,140:5830,139:5640,138:5550,137:5370,136:5270,
           135:5100,134:5000,133:4840}[a]
        normal=[0]
        all_caps=[0]
        for j in range(1,246):
            cap=min(-((3675-414*a)//50)*j//15, j*j*2//3, 38*j+d)
            other=min(cap,max(47*j,(j*j+3)//2))
            normal.append(max([other]+[normal[i]+normal[j-i] for i in range(1,j)]))
            all_caps.append(max([cap,normal[j]]+
                                [all_caps[i]+normal[j-i] for i in range(1,j)]))
        return all_caps

    @cache
    def secondary(k):
        # Direct integer minimum of the pair count, attained at
        # adjacent multiplicities. Include every feasible sum.
        def spare(s):
            h=s+9
            profile=max(w-18*j for j,w in terms[h])
            must(profile<=24+40*(s-33))
            gain=max((3*i*o+21*o-36*i-36*o)//2
                     for i in range(10) for o in range(s+1))
            must(gain<=6*(s-27))
            return 11*profile+10*gain
        single=[spare(s) for s in range(33,43)]
        sums={0:0}
        best=0
        cap=24*k//(1089-9*k)
        for t in range(1,cap+1):
            new={}
            for i,z in sums.items():
                for s,bill in enumerate(single,33):
                    d,r=divmod(i+s,k)
                    if d*((d-1)*k+2*r)<=9*t*(t-1):
                        new[i+s]=max(new.get(i+s,0),z+bill)
                        best=max(best,z+bill)
            sums=new
        must(best<=max(500*k-34000,10248),k,best)
        return Q(best,21)

    @cache
    def joint_caps(a):
        # Keep the two cases for a large complete pair separate.
        # Each case includes any number of components of zero value.
        p=38 if a<135 else 32
        d=4450 if a<130 else (4470,4580,4730,4840,5000,6120,6350,6410,6640,6700,6940)[max(a-130,0)]
        rate=-((3675-414*max(130,a))//50)
        basic=[0]
        few=[0]
        many=[0]
        for j in range(1,261):
            common=min(rate*j//15,2*j*j//3,p*j+d)
            simple=min(common,max(44*j,(j*j+3)//2))
            outside=min(common,49*j,max(38*j,(j*j+3)//2))
            basic.append(max([simple]+[basic[i]+basic[j-i] for i in range(1,j)]))
            few.append(max([outside]+[few[i]+few[j-i] for i in range(1,j)]))
            many.append(max([common,few[j]]+[many[i]+few[j-i] for i in range(1,j)]))
        return [max(58*j,basic[j],many[j]) for j in range(261)]

    def joint(n,a,raw):
        Z,H=at_eighteen(n,a)
        k=n-a
        if a<(126 if n<213 else 127 if n<219 else 130 if n<222 else 133):
            c=Q(10,21)
            pay=secondary(k)
            multiplier=0
        else:
            c=Q(22,119) if a<135 else Q(0)
            multiplier=8*(Q(12,7)-c) if a<135 else 14
            pay=multiplier*(raw+Q(n-4-2*(n%3==0),8)-Q(9,8)*k*(a-k+1))/9
        possible=[(Z-(22+multiplier)*261,261)]
        for j,maximum in enumerate(joint_caps(a)):
            w=min(maximum,Z-4*j)
            possible.append((w-(18+multiplier)*j+c*(Z-w-4*j),j))
        amount,j=max(possible)
        must(amount+pay<H,n,a,j,amount+pay,H)
        COUNT['joint bounds']+=1
        split_slack.append((H-amount-pay,n,a,j))

    def scaled(n,a):
        # Eliminate b separately using the two original price-nine bills.
        # The pure outsider count and the two kinds of omissions can differ.
        q=n-2*(n%3==0)
        k=n-a
        raw=Q(191*q,2)-697-a*k
        if n<258:raw-=Q(3,4)*(q-4)
        if n<255:raw-=Q(q-4,2)
        if n<249:raw-=Q(7,4)*(q-4)
        if n<246:raw-=Q(q-4,4)
        if n<243:raw-=Q(3,4)*(q-4)-9
        if n<240:raw-=Q(q-16,2)
        if n<237:raw-=Q(3*(q-8),2)
        if n<234:raw-=q-4
        if n<231:raw-=q-7
        if n<225:
            raw-=q-10
            if n<222:raw-=Q(3*(q-4),2)
            if n<219:raw-=q-4
            if n<216:raw-=Q(3*(q-12),2)
            if n<213:raw-=Q(q-4,2)
            if a<=(131 if n<216 else 134 if n<219 else 136 if n<222 else 140):
                joint(n,a,raw)
                return
        U=k*(a-k+1)
        l=a*(a-1)-U
        rho=Q(3*a-(33 if a>=148 else 23),5) if n>=228 else Q(-((3675-414*a)//50),15)
        # Eliminate the uncovered cross count v using v+g/2 <= q-4.
        # g is the number of ordered A-A nontriple partners.
        remain=raw-Q(9,8)*U+Q(q-4,8)-9*l/(rho+8)
        if n<216:
            must(rho+8>=72)
            remain-=9*(q-4)/(rho+8)
        omission=Q(9,8)-9/(rho+8)
        missing=Q(9,10)-27/(rho+8)
        must(omission>Q(1,16) and missing>0)
        if a>(131 if n<216 else 134 if n<219 else 136 if n<222 else 140 if n<225 else 141 if n<228 else 142 if n<231 else 144 if n<234 else 146 if n<237 else 149 if n<243 else 150 if n<249 else 154 if n<252 else 153 if n<255 else 155):
            must(remain<0,n,a)
            COUNT['large size payment']+=1
            return
        Z,H=at_eighteen(n,a)
        if n<228:
            c=Q(10,21)
            opt=[(Z-22*246,246)]
            for j,u in enumerate(ranked_caps(a)):
                val=min(u,Z-4*j)
                opt.append((val-18*j+c*(Z-val-4*j),j))
            primary,j=max(opt)
            amount=primary+max(0,remain)*max((Q(12,7)-c)/omission,(1-c)/missing)
            must(amount<H,n,a,j,amount,H)
            COUNT['ranked bounds']+=1
            split_slack.append((H-amount,n,a,j))
            return
        if n<246:
            # Price the shared pure budget at one half. Keep the original
            # slopes on O and missing directions in the remaining account.
            options=[(Z-22*245,245)]
            for j,y in enumerate(direction_caps(n,a)):
                options.append((Q(min(y,Z-4*j)+Z,2)-20*j,j))
            primary,j=max(options)
            amount=primary+max(0,remain)*max(Q(17,14)/omission,Q(1,2)/missing)
            must(amount<H,n,a,j,amount,H)
            COUNT['direct bounds']+=1
            split_slack.append((H-amount,n,a,j))
            return
        c=max(Q(w-18*j,w+4*j) for j,w in terms[a] if j)
        secondary=max(Q(w,j) for i in range(42,50) for j,w in terms[i] if j)
        must(secondary<=23)
        # The early block uses the mixed bound through 42. Else use the exact slope.
        mu=Q(12,7) if n<252 else Q(80,47)*(secondary-18)/(secondary-Q(840,47))
        upper=c*Z+max(0,remain)*max((mu-c)/omission,(1-c)/missing)
        must(upper<H,n,a,upper,H)
        COUNT['direct bounds']+=1

    for n in (range(204,207) if tile else range(207,210) if piece else range(210,213) if only_210 else range(210,261) if scale else range(261,267) if credit else range(267,270) if mesh else range(270,282)):
        start=76 if n<216 else 77 if n<225 else 80 if n<228 else 84 if n<231 else 86 if n<246 else 88 if scale else 90
        upper=127 if tile else 130 if piece else 131 if n<216 else 134 if n<219 else 136 if n<222 else 140 if n<225 else 141 if n<228 else 142 if n<231 else 144 if n<234 else 146 if n<237 else 149 if n<243 else 150 if n<249 else 154 if n<252 else 153 if n<255 else 155
        picked=[r for r in rows if r[0]-1<=n<=r[1]]
        cases=Counter()
        raw=0
        zero=0
        demand=[]
        ntests=0
        for prefix,blocks in groupby(picked,key=lambda q:q[:7]):
            first,end,u,v,xmin,xmax,other=prefix
            must(first%3==1 and 33<=xmin<=xmax<=160)
            nref=max(n,first)
            lines=list(blocks)
            if u:
                must(start<=u<=v<=(upper if scale else 160) and 9*n<u*u)
                for a in range(u,v+1):
                    for x in range(xmin,xmax+1):
                        cases[a,x]+=1
                        budget,cap=inspected(n,a,x)
                        must(min(a,x+9)<=other or budget<2*((a-9)*(other+1)+162),
                             "second",n,a,x,other)
                        for entry in lines:
                            price,money,tax=entry[-3:]
                            if not fits(a,price,tax,cap,money):
                                must(mesh and x<=42 and tax==0 and mixed(n,a,price,money),
                                     "reserve",n,a,x,entry)
                                COUNT['mixed price uses']+=1
                            raw+=1
            else:
                must(v==0 and other==start-1 and xmin==33 and xmax==160)
                for a in range(start):cases[a,0]+=1
            edge=Q(31) if tile and not u else Q(0)
            for row in lines:
                w,z,price,money,tax=row[-5:]
                must(1800<=price<=2700 and tax>=0 and money>=0)
                must(u or (money==tax==0))
                left,right=Q(w,1000),Q(z,1000)
                must(left==edge<right)
                edge=right
                p=Q(price,100)
                actual=n*(n-1)-(n-4-(2 if n%3==0 else 0))*(((2 if n<210 else 4 if n<213 else 7 if n<216 else 8 if n<219 else 11 if n<222 else 14 if n<234 else 17 if n<237 else 20 if n<240 else 23 if n<243 else 26 if n<249 else 29 if n<252 else 32 if n<255 else 35 if n<258 else 38 if n<264 else 41) if credit else 44)+Q(19,2)*p)+24*(11*(2+p/2)-7)/4-36*((n<243)+(n<240))-12*(n<216)-21*(n<213)-3*(n<210)
                # Euler subtracts 24R in the price bound.
                need=nref**2-45*nref+266-p*Q(19*nref-142,2)-money+(8334 if tile else 8460 if n<210 else 8175 if n<213 else 7686 if n<216 else 7596 if n<219 else 7056 if n<222 else 6498 if n<225 else 6588 if n<228 else 6678 if n<231 else 6768 if n<234 else 6165 if n<237 else 5544 if n<240 else 4941 if n<243 else 4320 if n<246 else 4374 if n<249 else 3690 if n<252 else 2988 if n<255 else 2268 if n<258 else 1530 if scale else (1548 if n<264 else 783) if credit else 0)
                must(actual-money>=need>0,n,row,need,actual-money)
                demand.append(need)
                tested=False
                for a in range(42,other+1):
                    y=pay(a,price,tax)
                    if not y:continue
                    must(right<a,row,a)
                    def diff(t):
                        return need*(a-t)**2-Q(y,100)*(a-9)*area(t,nref,u)
                    prove((n,row,a),diff(left),diff(right),diff((left+right)/2))
                    ntests+=1
                    tested=True
                if not tested:zero+=1
            must(edge>=9 and area(edge,nref,u)<=0,n,prefix,edge)
        if piece:
            for a in (range(109,128) if tile else range(120,131)):
                Z,H=at_eighteen(n,a)
                slack=slice_direct(n,a,Z,H,secondary)
                must(slack>0,n,a,slack)
                split_slack.append((slack,n,a))
                for x in range(33,43):cases[a,x]+=1
        elif scale:
            for a in range(120 if n<225 else 133 if n<228 else 136 if n<231 else 143 if n<246 else 148,157 if n<213 else 161):
                scaled(n,a)
                for x in range(33,(43 if n<252 else 41) if a<=upper else 161):cases[a,x]+=1
        elif mesh:
            for a in range(154,161):
                direct(n,a)
                for x in range(33,43):cases[a,x]+=1
        expect={(a,x) for a in range(start,128 if tile else 131 if piece else 157 if n<213 else 161) for x in range(33,161)}|{(a,0) for a in range(start)}
        must(set(cases)==expect and set(cases.values())=={1},n)
        COUNT['size cases']+=len(cases)
        COUNT['reserve checks']+=raw
        COUNT['unshifted quadratics']+=ntests
        COUNT['zero rows']+=zero
        info.append([n,len(picked),len(cases),raw,ntests,zero,str(min(demand)),'PASS'])
    if split_slack:print('least independent partition slack',min(split_slack))
    header='n rows cases reserves quadratics zero minimum_demand result'.split()
    if only_210 or (piece and not save_slice):
        with OUT.open(encoding='ascii',newline='') as f:
            reader=csv.reader(f)
            must(next(reader)==header)
            for record in info:
                must(next(reader)==list(map(str,record)),record)
            if piece:must(next(reader,None) is None)
    else:
        with OUT.open('w',encoding='ascii',newline='') as f:
            writer=csv.writer(f,lineterminator='\n')
            writer.writerow(header)
            writer.writerows(info)
    print('Lean and CSV records',len(prof),len(rows))
    print('individual checks',info[0][0],info[-1][0],dict(COUNT))
    print('least demand',min(Q(r[-2]) for r in info))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--mesh',action='store_true')
    group.add_argument('--credit',action='store_true')
    group.add_argument('--scale',action='store_true')
    args=parser.parse_args()
    inspect_all(args.mesh,args.credit,args.scale)

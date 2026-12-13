"""Independent rational replay for the charges at 222 through 233.

The bits are exterior G slots and the variables are payments. There is
no enumeration of point sets, line arrangements, or matroids.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from check_282_cap import require


def audit(H,cover,twins=False,paired=False):
    require(not paired or twins)
    require(not twins or cover)
    count=Counter()
    per=(H-2)/2
    q=H/2 if cover else per
    free=q-Q(3,2)
    half=(q-free/2)/2
    payment=Q(3,4) if cover else 3
    price=3+4*per+cover+q+2*half-(free/2 if cover else Q(3,2))
    R=price-(Q(7,8) if paired else Q(5,8) if twins else Q(1,2) if cover else Q(3,2))
    G=3+3*per+2*half
    beta=Q(33,8) if paired else Q(31,8) if twins else Q(7,2) if cover else 2*half+9
    extra=Q(3,2) if paired else 1 if twins else Q(1,2) if cover else 3
    shared=Q(5,8) if paired else Q(1,8) if twins else 0 if cover else Q(3,2)
    reserve=0 if cover else 3
    def isolated(n,p):
        return n*(half-payment)+p*reserve
    U=3+per+max(isolated(j,1) for j in range(3))
    def split(e,b,linked):
        return (3+3*per+cover+isolated(e,1-linked)
                +(half if b else q)+linked*(extra-e*free*twins-paired*free/2))
    def blocks(slots):
        seq=(1,)+slots+(1,)
        return [seq[i:i+3] for i in range(0,8,2)]
    def price_block(i,adj,sizes,outer):
        lit=sizes[i]
        if lit!=2:return (3,U,None,G)[lit]
        left,right=adj[i][0],adj[i][2]
        base=3+2*per
        prev=outer if i==0 else sizes[i-1]==3
        post=outer if i==3 else sizes[i+1]==3
        if not (left and right):
            if not (prev or post):return base+q
            j=i+1 if left else i-1
            # A common absent flank with both middles present
            # excludes the second proposal.
            return base+(half if adj[j][1] else 2*half)
        lzero=i>0 and adj[i-1]==(1,0,1)
        rzero=i<3 and adj[i+1]==(1,0,1)
        return base+max(isolated(prev,l)+isolated(post,r)
                for l,r in product((0,1),repeat=2)
                if not (l and r or l and lzero or r and rzero))
    for slots in product((0,1),repeat=7):
        if all(slots):continue
        pattern=blocks(slots)
        sizes=list(map(sum,pattern))
        deficient=[i for i,k in enumerate(sizes) if k<3]
        bill=beta+price-R+sum(price_block(i,pattern,sizes,1)-G for i in range(4))
        if bill>0:
            if len(deficient)==1:
                require(pattern[deficient[0]]==(1,0,1))
                require(bill<=free+extra and bill<=2*free+reserve+twins*Q(3 if paired else 1,4))
                count['one missing middle']+=1
            else:
                require(len(deficient)==2 and min(sizes)==2)
                i,j=deficient
                require(j==i+1)
                if not pattern[i][2]:
                    require(bill<=shared)
                    count['shared apex']+=1
                else:
                    require(bill<=free)
                    count['two missing middles']+=1
        count['four G']+=1
        for linked in (0,1):
            e,b=int(sizes[0]==3),int(sizes[3]==3)
            total=beta+split(e,b,linked)+sum(price_block(i,pattern,sizes,0)-G for i in range(4))
            if paired and any(pattern[i:i+2]==[(1,1,0),(0,1,1)] for i in range(3)):
                total-=shared
            if paired:require(total<=R,slots,total)
            if total>R:
                require(len(deficient)==1 and pattern[deficient[0]]==(1,0,1),slots,total)
                require(total-free<=R,slots,total)
                if not e and not linked:require(total-reserve<=R)
            count['split']+=1
        # A link to a deficient shared apex. Both isolated letters
        # have a known arrival status and neither side has a request.
        e,b=int(sizes[0]==3),int(sizes[3]==3)
        # The inner D neighbors could propose too. Additional
        # arrivals reduce the first account, and the cover uses T.
        corner=H+1+q if cover else 3+2*per+isolated(e,1)+isolated(b,1)
        total=beta+shared+corner+sum(price_block(i,pattern,sizes,0)-G for i in range(4))
        require(total<=R,pattern,total,R)
        count['opposite isolates']+=1
    for full in product((0,1),repeat=4):
        if all(full):continue
        used=0
        for i in range(4):
            if full[i]:
                used+=price
                continue
            single=Q(31,16) if paired else Q(33,16) if twins else Q(9,4) if cover else half+3
            l,r=full[i-1],full[(i+1)%4]
            options=[3+2*single,3+2*per+q+single*(not (paired and l and r))]
            options.extend(3+2*per+cover+shared+isolated(a,1)+isolated(b,1)
                           for a,b in product(range(3),repeat=2))
            if not (l and r):options.append(G+single)
            options.extend(split(e,b,t) for e,b,t in product((0,1),repeat=3)
                           if (e>=l and b>=r) or (b>=l and e>=r))
            used+=max(options)
        require(used<=4*R)
        count['regular faces']+=1
    return count


if __name__=='__main__':
    results=audit(Q(9,2),True)
    print('two-sided cover',dict(audit(Q(9,2),True,twins=True)))
    print('opposite cuts',dict(audit(Q(9,2),True,twins=True,paired=True)))
    for h in (Q(11),Q(31,2)):results.update(audit(h,False))
    print('local counts',dict(results))

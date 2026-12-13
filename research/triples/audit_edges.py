"""Price every simultaneous choice in sixteenths for pairs beside a failed face."""
from collections import Counter
from itertools import product
from check_282_cap import require


prices = [
    (182,138,124,68,124,-68,78,12,83,12,32,79,22,20,15,12,0,10,24),
    (400,312,264,168,288,-176,192,48,184,0,64,188,32,72,24,48,48,24,48),
    (598,438,372,222,396,-284,210,48,265,72,82,287,32,108,33,48,48,24,48),
]


def corners(values):
    R,G,T,U,K,F,beta,take,B,Q0,c,double,drop,per,half,refund,reserve,link,L = values
    cover = not reserve
    z = 16 if cover else 0
    q = T-48-2*per
    s = q-2*half
    count = Counter()
    least = 1000000

    # Rebuild the available money at each of the two transverse
    # singleton supports. A new paired claim occupies at most one end.
    for signs in product((0,1), repeat=2):
        if not any(signs):
            continue
        for ends in product((0,1), repeat=4):
            if any(sum(ends[2*j:2*j+2]) > 1 for j in range(2) if signs[j]):
                continue
            require((8-sum(ends))*s+reserve >= sum(signs)*take+2*reserve)
            count['two doubles'] += 1
    for l,r in product((0,1), repeat=2):
        require((4-l-r)*s >= take)
        count['one double'] += 1
    require(2*(G-B)-R+16 == F+take)
    require(16+G-2*(c+double) == F)
    require(16+G+T//2-R-Q0-(beta+take) <= F)
    require(G-2*B-T+R >= take)

    # Shared cost at an untouched neighbor. Count the used triangular
    # sectors and the faces whose two sides are still regular.
    for failed in product((0,1),repeat=4):
        f=sum(failed)
        if f<2:
            continue
        for paid in product((0,1),repeat=4):
            if any(paid[j] and failed[j-1]==failed[j] for j in range(4)):
                continue
            if any(not failed[j-1] and paid[j-1] and paid[j] for j in range(4)):
                continue
            bill=16-f*R+sum(paid)*(beta+take)
            for j in range(4):
                if not failed[j-1] and not failed[j]:
                    share=paid[j-1]+paid[(j+1)%4]
                    bill += (G,T//2,(U+2)//3)[share]
                if failed[j-1] and not paid[j-1] and not paid[j]:
                    bill += 2*(B+T-R)
            require(bill<=F,failed,paid,bill,F)
            count['ordinary']+=1

    # Choose all the requests simultaneously, distinguishing the
    # boundary and the double even when their two prices agree.
    fee=1 if cover else 0
    for fail in product((0,1), repeat=6):
        if sum(fail)<2:
            continue
        for exc in product((0,1), repeat=6):
            g=sum(not (fail[i-1] or fail[i] or exc[i-1] or exc[i] or exc[(i+1)%6])
                  for i in range(6))
            vertex=(48,U,T,G)[g] if any(exc) else G if g==3 else K
            across=sum(fail)==2 and any(fail[i] and fail[i+3] for i in range(3))
            if not cover and not any(exc) and across:
                vertex+=48
            faces=[]
            for i,active in enumerate(fail):
                if not active:
                    continue
                sides=[]
                for j,d in [(i,-1),((i+1)%6,1)]:
                    adj=exc[(j+d)%6]
                    choices=[(0,'-')]
                    if not fail[(i+d)%6]:
                        if exc[j]:
                            choices.append((Q0,'q') if adj else (B,'b'))
                        elif adj and not fail[(i+2*d)%6]:
                            choices.append((double+fee,'d') if fail[(i+3*d)%6]
                                           else (c+fee,'a'))
                    sides.append(choices)
                bills=[]
                for (l,L1),(r,L2) in product(*sides):
                    x=exc[i]+exc[(i+1)%6]
                    free=(L1=='-')+(L2=='-')
                    top=free*beta//2
                    if not x and free:
                        top=max(top,(1+free)*drop)
                    if x==1 and not (r if exc[i] else l):
                        top+=drop
                    if cover and x==2 and L1==L2=='b':
                        top-=12
                    bills.append((l+r+top,L1+L2))
                faces.append(bills)
            for payments in product(*faces):
                requests=''.join(req for _,req in payments)
                bill=vertex+sum(amount for amount,_ in payments)
                if requests=='dddd':
                    require(across and sum(exc)==2)
                    bill-=4*fee
                    count['paired']+=1
                if across and all(exc[i]!=exc[i-1] for i in range(6)) and requests.count('b')==2:
                    bill-=24
                    count['shared']+=1
                least=min(least,R*sum(fail)-bill)
                require(bill<=R*sum(fail),R,fail,exc,requests,bill)
                count['requests']+=1
            count['masks']+=1
    require(least>=0,values,least)

    # The double cases with no exceptional ray on either face.
    if cover:
        for special in product((0,1),repeat=4):
            # The two opposite ends face the same two apices.
            debt=0
            for j in range(2):
                pair=special[j]+special[j+2]
                if pair==2:
                    debt+=2*fee
                if pair==1:
                    require(max(G+c+fee,48+2*(c+fee))+drop//2<=R)
            require(debt<=2*(G-take))
            count['mates']+=1

    def isolated(arrive, need):
        return (half-refund)*arrive+reserve*need

    def split(arrival, accepted, carry):
        transfer = L-s*(2*arrival+1)*cover
        return (48+3*per+z+isolated(arrival,not carry)+carry*transfer+
                (half if accepted else q))

    # Reconstruct individual charges on each block by its two ends.
    # A visible missing middle has at most one reservation, and a
    # missing shared flank with both middles has no second arrival.
    for bits in product((0,1), repeat=7):
        if all(bits):
            continue
        slots = (1,)+bits+(1,)
        blocks = [slots[i:i+3] for i in range(0,8,2)]
        sizes = list(map(sum,blocks))
        missing = [b == (1,0,1) for b in blocks]
        request = sum(blocks[i:i+2] == [(1,1,0),(0,1,1)] for i in range(3))
        eligible = set()
        for j, n in enumerate(sizes):
            if n < 3:
                continue
            if j and blocks[j-1][1]:
                eligible.add(j)
            if j < 3 and blocks[j+1][1]:
                eligible.add(j+1)

        if blocks[1:3]==[(0,1,1),(1,1,0)] and blocks[0][1] and blocks[3][1]:
            eligible.add(2)

        def block(j, four):
            n = sizes[j]
            if n != 2:
                return [48,U,0,G][n]
            left = four if not j else sizes[j-1] == 3
            right = four if j == 3 else sizes[j+1] == 3
            base = 48+2*per
            if not missing[j]:
                if not left and not right:
                    return base+q
                far = j+1 if left else j-1
                return base+half*(2-blocks[far][1])
            charges = []
            for l,r in product((0,1),repeat=2):
                if l and (r or (j and missing[j-1])):
                    continue
                if r and j < 3 and missing[j+1]:
                    continue
                charges.append(isolated(left,l)+isolated(right,r))
            if four and cover and j in (1,2) and sizes.count(3)==3:
                return base+2*(half-16)
            return base+max(charges)

        for shape in ('four','split','opposite'):
            total = 16-R+sum(block(j,shape == 'four') for j in range(4))
            total -= 2*R+take*len(eligible)+request*link
            x,y = sizes[0] == 3, sizes[-1] == 3
            if shape == 'four':
                total += drop-take*(blocks[0][1]+blocks[3][1])
                if sizes.count(3) == 3:
                    total -= min(2*s+L,4*s+reserve+2*s*cover)
                if sizes.count(3) == sum(missing) == 2:
                    total -= 2*s+min(reserve,2*s)
            elif shape == 'split':
                total += max(split(x,y,linked) for linked in (0,1))-R-y*take
                if not y and sizes.count(3) == 3:
                    total -= (2-cover)*s
            else:
                top = 48+2*per+z+sum(max(isolated(i,1) for i in range(m,3)) for m in (x,y))
                total += min(K,top)+link-R
            require(total <= F, shape, values, blocks, total, F)
            count[shape] += 1

    # Each nonfull corner can be cheap or put its pair on
    # either side. Charge the forced edges at the end.
    for sets in product(((0,0),(1,1),(1,0),(0,1)), repeat=4):
        full=[l+r==2 for l,r in sets]
        if all(full):
            continue
        total=0
        for j,(l,r) in enumerate(sets):
            if full[j]:
                total+=R+drop
            elif l+r==1:
                ll,rr=full[j-1],full[(j+1)%4]
                total+=max(split(rr if l else ll,ll if l else rr,t) for t in (0,1))
            else:
                total+=max(T,K+link,G)
        edges=sum(sets[i][0] and sets[i-1][1] for i in range(4))
        require(total-edges*take<=4*R,sets,total,edges)
        count['regular']+=1
    return dict(count), least


if __name__ == '__main__':
    for values in prices:
        counts, slack = corners(values)
        print('quadrilateral edges',values[0],counts,'minimum mask slack in sixteenths',slack)

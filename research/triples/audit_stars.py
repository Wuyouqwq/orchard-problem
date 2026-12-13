"""Six-ray and edge checks. Symbols denote local costs and upper bounds only."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter

count=Counter()


def need(ok,*msg):
    if not ok:raise ArithmeticError(msg)


def defects():
    # D is an obstructed neighbour. An opposite D pair is a singleton.
    for bits in product([0,1],repeat=6):
        D={i for i,b in enumerate(bits) if b}
        G=set(range(6))-D
        opp=lambda i:(i+3)%6
        singles={i for i in range(3) if {i,i+3}<=D}
        doub={i for i in G if {(i-1)%6,(i+1)%6}<=D}
        three={i for i in D if {(i-1)%6,(i+1)%6}<=D}
        for i in doub:
            inc=0
            for d in (-1,1):
                if (i+2*d)%6 in D:
                    inc+=1
                    need(opp((i-d)%6)==(i+2*d)%6)
                    need((i-d)%3 in singles)
            if inc==2:
                need(len(singles)>=2 and len(G)<=2 and len(doub)<=2)
                need(2*len(G)<=4)
                count['two designations at one end']+=1
        if not singles:
            if len(D)==3:
                need(three or doub,bits)
                for a in three:
                    for d in (-1,1):
                        need((a+2*d)%6 in G and opp((a+2*d)%6)==(a-d)%6)
            if not three and not doub:
                need(any(opp(i) in G for i in G),bits)
        # Opposite incident rays at v. The two edges are on one support.
        for i in G:
            if opp(i) not in G:continue
            for d in (-1,1):
                p=(i+d)%6
                if p not in D:continue
                if opp(p) in D:need(p%3 in singles)
                q=(i+2*d)%6
                if q in D:
                    need(len({i%3,p%3,q%3})==3)
                    if i in doub or opp(i) in doub:need(singles)
        count['G masks']+=1


def marks():
    # For a token on edges 0..l-1 test all opposite flags that
    # can conflict with it. Edge j has endpoints j and j+1.
    for l in [1,2]:
        for mask in product([0,1],repeat=l+2):
            opposite={i-1 for i,b in enumerate(mask) if b}
            conflicts=[(i,j) for i in range(l) for j in opposite if abs(i-j)<=1]
            centers=set()
            for i,j in conflicts:
                if i==j:centers.update([i,i+1])
                else:centers.add(max(i,j))
            if not centers:continue
            choices=[1] if l==2 and len(centers)>1 else centers
            for cut in choices:
                for i,j in conflicts:
                    need(cut in (i,i+1,j,j+1),l,mask,cut,i,j)
                if not any(i!=j and cut==max(i,j) for i,j in conflicts):
                    if not any(i==j and cut in (i,i+1) for i,j in conflicts):
                        need(l==2 and cut==1 and centers=={0,2},l,mask,cut)
                        need(len(set(conflicts))==2)
                count['mark choices']+=1


def opposite_cuts():
    # Central vertices -1,0,1. Edges -1 and 0 have the two flags of
    # the pair, no double. The other side has flags on -2 and 1.
    # They cannot be paired inward on edges -1 or 0.
    choices=[]
    for side in (-1,1):
        inner=side
        outer=2*side
        endpoints={inner,outer}
        cuts=set()
        for opposite in product([0,1],repeat=3):
            # edge adjacent outward, double on this flag, double farther on
            for paired_out in (False,True):
                marks={inner}
                if opposite[0]:marks.add(outer)
                if opposite[1]:marks.update(endpoints)
                if paired_out and opposite[2]:marks.update({outer,3*side})
                if paired_out:
                    allowed={outer} if len(marks)>1 else marks
                else:
                    allowed=marks
                need(allowed<=endpoints)
                cuts.update(allowed)
        need(cuts==endpoints)
        choices.append(cuts)
    for a,b in product(*choices):
        points=set(range(a+1,b))
        need(b-a+1<=5 and 0 in points and points-{0}<={-1,1})
        # At either cut, inward credit needs a D within three edges.
        # Even if D is as near as possible, it is at least four away.
        need(3-a>3 and b+3>3)
        need(3*(1+len(points-{-1,1}))<=9)
        count['complementary cut distances']+=1


def price(H,cover,complement=False,pentagon=False):
    if cover:
        q=H/2
        s=(H-3)/4
        spare=s+Q(1,2) if pentagon else s
        T=H+1+q
        R=3+2*(H-2)+1+q+(q-s)
    else:
        q=(H-2)/2
        s=(H-5)/4
        spare=q-s if pentagon else s if complement else s-Q(3,2)
        T=H+1+(q if pentagon else max(q,q-s+3))
        R=(11*H-7)/4
    r=q-s
    G=3+3*(H-2)/2+r
    U=3+(H-2)/2+r
    if not cover:
        # Short paths and repeated cuts, including zero, one or two credits.
        need(0<=spare and r>=3 and s>=Q(3,2) and r-Q(3,2)>=(0 if pentagon else spare))
        if pentagon:
            need(4*s>=6)
        elif complement:
            for claimed in range(5):
                for mutual in range(1+min(claimed,4-claimed)):
                    need(8*s-claimed*s-mutual*spare>=6)
        else:
            need(2*s>=s+spare+Q(3,2) and 8*s-4*(s+spare)>=6)
        for size in range(2,6):
            need(H-2>=3*(size-2))
            if size<=4:need(H-2-3*(size-2)>=3)
            if size<=3:need(H-2-3*(size-2)>=6)
        need(H-2>=3*3 and H-2-6>=0 and 2*(H-2-3)>=H-2)
        # At b/e<=1/2 and >=1/2 check the weaker endpoint of each line.
        need(q>=3 and q/2>=Q(9,4))
    # Symbols are G, regular D and exceptional D.
    for row in product("GDE",repeat=6):
        def letter(i):return row[i%6]
        exc=row.count("E")
        if not any(letter(i)!='G' and letter(i+1)!='G' for i in range(6)):continue
        if any(letter(i)=='E' and 'G' in (letter(i-1),letter(i+1)) for i in range(6)):continue
        g=row.count("G")
        z=sum(letter(i)==letter(i+3)=='G' for i in range(3))
        cost=3+g*(H-2)/2+(z if cover else 0)
        isolated=[]
        for i in range(6):
            if letter(i)!='G' or letter(i-1)=='G':continue
            length=1
            while letter(i+length)=='G':length+=1
            need(1<=length<=4)
            if length>=3:
                cost+=r+(length-3)*q
                continue
            allowed=sum(letter(i+t)=='D' and letter(i+t+d)!='G'
                        for t,d in [(-1,-1),(length,1)])
            # One acceptance at length two if any. All arrivals are
            # rejected at a length-one block.
            if length==2:
                cost+=max(q,r*allowed/2)
            elif cover:cost+=r*allowed/2
            else:
                isolated.append((i,allowed))
                cost+=max(3+(r-3)*j/2 for j in range(allowed+1))
        if pentagon and exc and len(isolated)==2:
            need(not cover and all(j<=1 for _,j in isolated))
            # Both isolated letters would require four G rays around
            # their intervening D, leaving only two opposite D rays.
            (i,_),(j,_)=isolated
            need((i-j)%6 in (2,4) and letter((i+3)%6)!='G')
            need(not any(t in (0,3) and (t+1)%6 in (0,3) for t in range(6)))
            cost-=Q(3,2)
        need(cost<=R,row,H,cover,cost,R)
        if g<=3:need(cost<=R-spare,row,H)
        if exc:need(g<=3 and cost<=G,row,H)
        if exc and g<=2:need(cost<=T,row,H)
        if exc>=2:need(g<=2)
        if g<=1:need(cost<=U,row,H)
        if not g:need(cost<=3,row,H)
        count['regular six-ray price tests']+=1


def missing_ray(H,cover):
    """Test the outer slots W,A,B,Z when the two slots at Y are G."""
    q=H/2 if cover else (H-2)/2
    s=(H-3 if cover else H-5)/4
    r=q-s
    G=3+3*(H-2)/2+r
    U=3+(H-2)/2+r
    T=H+1+q
    R=3+2*(H-2)+cover+q+r
    target=s+Q(1,2)+s if cover else r+Q(3,2)
    # Slots alternate shared apex, middle, shared apex, ... . The
    # all-G case was excluded using the projective determinant.
    for inner in product((0,1),repeat=7):
        slots=(1,)+inner+(1,)
        if all(slots):continue
        blocks=[slots[i:i+3] for i in range(0,8,2)]
        losses=[i for i,b in enumerate(blocks) if sum(b)<3]
        saving=sum(G-[3,U,T,G][sum(b)] for b in blocks)
        count['outer slot masks']+=1
        if saving>=target:continue
        need(len(losses)==1 and blocks[losses[0]]==(1,0,1))
        # Both letters are isolated. With no three-D reservation the
        # only possible arrivals are the two from the outer ends.
        need(G-(H+1+r)>=target)
        if cover:continue
        # At the intervening D, the middle neighbor is D, its two
        # neighbors G. A reservation at either of the latter puts a G
        # on the corresponding flank. There must be consecutive Ds.
        for left,far,right in product((0,1),repeat=3):
            if not (left or right):continue
            ray=(0,1,right,far,left,1)
            pairs=[i for i in range(6) if ray[i]==ray[(i+1)%6]==0]
            if not pairs:continue
            need(len(pairs)==1 and not far and left+right==1)
            isolated=[i for i in range(6) if not ray[i] and ray[i-1] and ray[(i+1)%6]]
            need(isolated==[0])
            need(all(ray[i] or ray[i-1] or ray[(i+1)%6] for i in range(6)))
            for near_A,far_A in product((0,1),repeat=2):
                # The second end here abuts the length-two G block.
                duo=r/2 if far_A else q
                spare=R-3-3*q-duo-(r/2+Q(3,2))
                spare-=(near_A+far_A)*target/2
                need(spare>=0 and saving+spare>=target,H,ray,near_A,far_A)
                count['intervening D payments']+=1


def free_ends(H,cover):
    # One missing exterior letter. The remaining D is regular, with
    # consecutive neighbors v,w,v'. At least one of the two flanks
    # must be D. At that v there is a transverse singleton.
    s=(H-3 if cover else H-5)/4
    q=H/2 if cover else (H-2)/2
    r=q-s
    beta=Q(3,2) if cover else r+3
    price=3+3*(H-2)/2+r
    T=H+1+q
    need(price-T+2*s>=beta)
    for a,b,c in product((0,1),repeat=3):
        # Zero means D. Positions 2 and 4 are the flanks at t.
        star=(0,1,a,b,c,1)
        if all(star[j] or star[j-1] for j in range(6)):continue
        need(a==0 or c==0)
        for flank in (a,c):
            if flank:continue
            for other in (0,1):
                # The two edges incident with the flag endpoint v
                # are v-b and v-t. t is D, therefore no adjacent flag.
                ray=(0,0,0,0,other,1)
                need(ray[0]==ray[3]==ray[2]==0 and ray[5])
                n=sum(ray)
                if not cover and n==1:
                    # At most two transfers of 2s, two primary claims,
                    # and three units for at most one double.
                    need(8*s>=4*s+2*s+3)
                elif n==2:
                    need(all(not (ray[i] and not ray[i-1] and not ray[(i+1)%6])
                             for i in range(6)))
                count['free singleton ends']+=1
    # An ordinary neighbor of a center with >=2 failures can require
    # a transfer only at an edge with just one adjacent failed sector.
    for row in product((0,1),repeat=4):
        if sum(row)<2:continue
        adjacent=sum(row[j]!=row[j-1] for j in range(4))
        untouched=sum(not row[j] and not row[j-1] for j in range(4))
        need(untouched<=1 and adjacent<=4 and (not untouched or adjacent<=2))
        count['ordinary sectors']+=1


def two_losses(H):
    """Resolve the remaining exterior masks and all no-request split costs."""
    q=(H-2)/2
    s=(H-5)/4
    r=q-s
    R=3+5*q+r
    beta=r+Q(9,2)
    half=beta/2
    # An A end has three G neighbors. At two G neighbors the
    # unpaid part falls by r. Fewer letters cannot leave any debt.
    def unpaid(g):
        return max(0,half-[3*q+r,2*q,r,0][g])
    for a,b in product(range(4),repeat=2):
        debt=unpaid(a)+unpaid(b)
        accepted=a==b==3
        pair=r/2 if accepted else q
        split=3+3*q+pair+(r+3)/2
        need(split+debt<=R)
        # At an intervening vertex with a forced D flank the singleton
        # costs at most r/2. It can make a further transfer of 3/2.
        need(3+3*q+pair+r/2+debt+Q(3,2)<=R)
        count['opposite split accounts']+=1
    for mask in product((0,1),repeat=7):
        if all(mask):continue
        slots=(1,)+mask+(1,)
        blocks=[slots[i:i+3] for i in range(0,8,2)]
        losses=[i for i,b in enumerate(blocks) if sum(b)<3]
        saved=sum([3*q+r,2*q,r,0][sum(b)] for b in blocks)
        count['two-loss masks']+=1
        if saved>=beta:continue
        need(len(losses)<=2 and all(sum(blocks[i])==2 for i in losses))
        if len(losses)==2 and losses[1]==losses[0]+1:
            i,j=losses
            if slots[2*j]==0:
                # One arrival is certain from the other (full) side.
                # Permit a second arrival, from the missing apex.
                for p,t in product((1,2),repeat=2):
                    need(saved+2*q-(p+t)*r/2>=beta)
                count['shared missing apex']+=1
            else:
                need(blocks[i]==blocks[j]==(1,0,1))
                # Four consecutive D rays at the shared G letter. No
                # proposal from either length-two missing block.
                need(saved+2*(q-(r+3)/2)>=beta)
                count['adjacent missing middles']+=1
            continue
        i=losses[0]
        need(blocks[i]==(1,0,1))
        need(i==0 or sum(blocks[i-1])==3)
        need(i==3 or sum(blocks[i+1])==3)
        # Just one free end is needed. If the separated pair needs
        # a reservation, also take 3/2 from the intervening D vertex.
        for reservation in (0,1):
            token=r+reservation*Q(3,2)
            need(saved+2*s+q-token+reservation*Q(3,2)>=beta)
        count['full neighbors available']+=1


def middle_flags():
    # At a middle incidence of a double assign two outer tokens.
    # All prices below are in the sum of the two cut systems.
    for H,cover in [(Q(9,2),True),(Q(11),False),(Q(31,2),False)]:
        per=H if cover else H-2
        s=(per-3)/4
        r=per/2-s
        target=Q(3,8) if cover else Q(3,2)
        # Single middle flag. Its own incidence is never a primary.
        for primaries in (0,1):
            need((2-primaries)*s>=target and per/2>=target)
        credit=Q(1,2) if cover else Q(3)
        for claims in (1,2):
            need(2*r>=credit*claims)
        # A run of at most three G letters is skipped in the
        # six-column account. For the five-column cover a single
        # cut may have a credit on each side. Two coincident cuts
        # have enough spare for four claims.
        if not cover:need(per>=9)
        need(2*(per-(2 if cover else 1)*credit)>=per)
        for distance in (1,2,3):
            paid=distance+1 if cover else 3*(distance-1)
            need(paid+credit<=per)
            for earlier in range(1,distance):
                paid=earlier+1 if cover else 3*(earlier-1)
                need(paid+2*credit<=per)
        if cover:
            need(2*credit>=2*target)
            continue
        # For each nonsingle endpoint use a single owner if there
        # are several incident doubles. At an assigned middle its
        # outer token is active, inactive with two credits (short
        # run), or inactive with one (spare after its first credit).
        for middles in (1,2):
            for debts in range(middles+1):
                for state in product(('cut','short','spare'),repeat=debts):
                    bill=6*debts
                    remaining=2*credit*middles
                    for mode in state:
                        if mode=='spare':
                            need(2*r-credit>=3)
                            remaining+=3
                        else:
                            bill-=3
                    need(remaining>=bill+2*target*middles)
                    count['middle double payments']+=1


def linked_ends(H,cover,boost=False,middle=False):
    # Re-evaluate affected exterior blocks with the two possible
    # rates for a free end. The surviving cases have either a shared
    # missing apex, or one or two isolated middle letters.
    q=(H if cover else H-2)/2
    s=(H-3 if cover else H-5)/4
    r=q-s
    extra=0 if cover else Q(3,2)
    gap=Q(7,8) if cover else r
    beta=Q(5,2) if boost else Q(19,8) if cover else r+6
    R=3+2*(H-2)+cover+q+r
    if middle:R-=Q(3,8) if cover else Q(3,2)
    for inner in product((0,1),repeat=7):
        if all(inner):continue
        slots=(1,)+inner+(1,)
        blocks=[slots[i:i+3] for i in range(0,8,2)]
        bad=[i for i,b in enumerate(blocks) if sum(b)<3]
        saved=sum([3*(H-2)/2+r,H-2,gap,0][sum(b)] for b in blocks)
        count['linked end masks']+=1
        if saved>=beta:continue
        need(len(bad)<=2 and all(sum(blocks[j])==2 for j in bad))
        if len(bad)==2 and bad[1]==bad[0]+1:
            i,j=bad
            if not slots[2*j]:
                for arrivals in product((1,2),repeat=2):
                    need(saved+2*q-sum(arrivals)*r/2>=beta)
            else:
                need(blocks[i]==blocks[j]==(1,0,1))
                need(saved+2*(q-r/2-extra)>=beta)
            continue
        i=bad[0]
        need(blocks[i]==(1,0,1))
        need(i==0 or sum(blocks[i-1])==3)
        need(i==3 or sum(blocks[i+1])==3)
        for a,b,c in product((0,1),repeat=3):
            star=(0,1,a,b,c,1)
            if all(star[j] or star[j-1] for j in range(6)):continue
            if not a and not c:
                need(saved+q-r+4*s>=beta)
                continue
            need(not b and a+c==1)
            for at_e,at_h in product((0,1),repeat=2):
                # The G block next to h accepts when h is A. At e
                # there is a second free end precisely when needed.
                cost=3+3*(H-2)/2+cover+r/2+(r/2 if at_h else q)
                cost+=beta-(2-at_e-at_h)*gap
                if middle:
                    # If there is another special center, an isolated
                    # arrival is possible only from its A end. With A
                    # on the isolated side use the opposite split rule.
                    if not at_e:cost-=r/2
                    else:cost-=gap if at_h else min(gap,2*s)
                    # Without a second debt use the full split price
                    # with no reservation at the isolated letter.
                    free=R-(3+3*(H-2)/2+cover+r/2+q)
                    need(saved+q-r-extra+2*s+free>=beta)
                need(cost<=R)
                given=2*s if at_e else R-cost
                need(saved+q-r-extra+2*s+given>=beta)
                count['linked intervening payments']+=1
    # At a split opposite Y an A on the pair forces an acceptance.
    # With A on the isolated side and another debt we have one free
    # end, either beside an interior vertex or at Y on the pair.
    baseline=3+3*(H-2)/2+cover+r/2+extra
    for isolated,paired in product((0,1),repeat=2):
        cost=baseline+(r/2 if paired else q)
        cost+=beta-(2-isolated-paired)*gap
        if isolated and paired:cost-=gap
        if isolated and not paired:cost-=min(gap,2*s) if middle else 2*s
        need(cost<=R)
        count['opposite Y payments']+=1


def ring_costs(H,cover):
    # Recompute full, split and deficient costs from individual
    # letters, using no constants from check_ring_rates.
    q=(H if cover else H-2)/2
    s=(H-3 if cover else H-5)/4
    half=(q-s)/2
    reservation=0 if cover else Q(3,2)
    per=(H-2)/2
    G=3+3*per+2*half
    h=G-(3+2*per+q)
    delta=Q(1,4) if cover else Q(3,2)
    beta=Q(5,2) if cover else 2*half+6
    R0=3+4*per+cover+q+2*half-(s if cover else Q(3,2))
    R=R0-delta
    isolated=half+reservation
    target=beta+delta
    need(h==Q(7,8) if cover else h==2*half)
    # An intervening vertex with a unique D flank is linked only
    # for one deficient block at a full opposite corner.
    debit=target-h-2*s-(q-half-isolated)
    def split(linked,e,b):
        first=half*e if linked else half+reservation
        return 3+3*per+cover+first+(half if b else q)+linked*(debit-2*s*e)
    for inner in product((0,1),repeat=7):
        if all(inner):continue
        word=(1,)+inner+(1,)
        blocks=[word[i:i+3] for i in range(0,8,2)]
        bad=[i for i,blk in enumerate(blocks) if sum(blk)!=3]
        amount=sum((3*per+2*half,2*per,h,0)[sum(blk)] for blk in blocks)
        count['full opposite ring masks']+=1
        if amount>=target:continue
        need(all(sum(blocks[i])==2 for i in bad))
        if len(bad)==3:
            i=next(i for i in bad if i-1 not in bad or i+1 not in bad)
            if blocks[i][1]:
                need(amount+q-2*half>=target)
            else:need(amount+min(q-isolated,2*s)>=target)
        elif len(bad)==2:
            i,j=bad
            if i+1!=j:
                need(blocks[i]==blocks[j]==(1,0,1) and amount+4*s>=target)
            elif not word[2*j]:
                # No proposal at the missing common apex. The four
                # G neighbors needed for it would leave only the
                # known triangular sector for a failure.
                need(amount+2*(q-half)>=target)
            else:need(amount+2*(q-isolated)+2*s>=target)
        else:
            need(len(bad)==1 and blocks[bad[0]]==(1,0,1))
            need(amount+q-2*half+4*s>=target)
            need(amount+q-half-isolated+2*s+debit==target)
    # At the adjoining regular quadrilateral mark just the full
    # corners. Permit all nonfull corners to incur the worst
    # compatible cost. A full neighbor forces the shared flank G.
    c=Q(25,8) if cover else beta/2
    for full in product((0,1),repeat=4):
        if all(full):continue
        total=0
        for i in range(4):
            left,right=full[i-1],full[(i+1)%4]
            if full[i]:
                total+=R0
                continue
            choices=[3+2*per+cover+4*half,3+2*per+q+c,3+2*c]
            if not (left and right):choices.append(G+c)
            for linked in (0,1):
                for e,b in product((0,1),repeat=2):
                    if e>=left and b>=right:choices.append(split(linked,e,b))
                    if e>=right and b>=left:choices.append(split(linked,e,b))
            total+=max(choices)
        need(total<=4*R,full,total,R)
        count['regular quadrilaterals']+=1
    # At a split facing the special center assume each end has at
    # least two G. The two interior blocks may contain fewer.
    for inner in product((0,1),repeat=7):
        word=(1,)+inner+(1,)
        blocks=[word[i:i+3] for i in range(0,8,2)]
        a,d,f,z=map(sum,blocks)
        if min(a,z)<2 or min(a,d,f,z)==3:continue
        e,b=int(a==3),int(z==3)
        for linked in (0,1):
            total=split(linked,e,b)+beta-(2-e-b)*h
            total-=sum((3*per+2*half,2*per,h,0)[j] for j in (d,f))
            if total>R:
                if not e:
                    need(d==f==3 and blocks[0]==(1,0,1))
                    # A D flank at the isolate is excluded when linked.
                    need(total-2*s<=R and (linked or total-reservation-half<=R))
                elif d==f==3:
                    need(not b and blocks[-1]==(1,0,1))
                    # A skipped single has q-3 spare for six directions.
                    need(total-2*s-(0 if cover else min(q-3,2*s,q-isolated))<=R)
                elif z==2 and d==3:
                    need(f==2)
                    gain=q-2*half if not word[6] else 2*(q-isolated)
                    need(total-gain<=R)
                else:
                    need(sorted([d,f])==[2,3] and total-2*s<=R)
            count['split opposite ring masks']+=1


def short_prices(H,cover):
    # Independent accounting in the sum of the two systems.
    # Test distances in the G run, then all patterns of missing
    # exterior slots. These are costs, not realizations.
    run=H if cover else H-2
    q=run/2
    s=(run-3)/4
    half=(q-s)/2
    old=Q(1,2) if cover else Q(3)
    credit=Q(3,2) if cover else Q(6)
    for distance in (1,2):
        for earlier in range(1,distance+1):
            charge=(earlier+1 if cover else 3*(earlier-1))
            need(credit+charge+old*(earlier<distance)<=run)
            count['rejection distances']+=1
    for active,second in product((0,1),repeat=2):
        funds=run if active else 4*half
        if second:funds+=run-(4 if cover else 6)
        need(funds>=credit+second*old)
        count['rejection with other end']+=1
    reserve=0 if cover else 3
    def isolated(arrivals,possible):
        return reserve*possible+arrivals*(half-credit/2)
    per=(H-2)/2
    regular=3+4*per+cover+q+2*half-(s if cover else Q(3,2))
    R=regular-(Q(1,2) if cover else Q(3,2))
    beta=Q(3) if cover else 2*half+Q(15,2)
    base=3+3*per+2*half
    h=base-(3+2*per+q)
    gain=base-3-per-max(isolated(j,True) for j in range(3))
    def split(e,b,linked):
        add=Q(3,2) if linked and not cover else 0
        return 3+3*per+cover+isolated(e,not linked)+(half if b else q)+add
    def lost_middle(l,r):
        return q-max(isolated(l,fr)+isolated(r,fl)
                     for fl,fr in product((0,1),repeat=2) if not (fl and fr))
    for word0 in product((0,1),repeat=7):
        word=(1,)+word0+(1,)
        if all(word):continue
        blocks=[word[i:i+3] for i in range(0,8,2)]
        sizes=list(map(sum,blocks))
        losses=(base-3,gain,h,0)
        bad=[i for i,n in enumerate(sizes) if n<3]
        needed=beta+regular-R-sum(losses[n] for n in sizes)
        count['short full opposite']+=1
        if needed>0:
            need(min(sizes)==2)
            if len(bad)==1:
                need(blocks[bad[0]]==(1,0,1))
                need(needed<=q-2*isolated(1,False)+2*s)
                need(needed<=lost_middle(1,1)+2*s+(0 if cover else Q(3,2)))
            else:
                # Take exposed ends only. A shared missing flank
                # cannot propose to the pair facing the full side.
                paid=0
                for i in bad:
                    l,r=int(i-1 not in bad),int(i+1 not in bad)
                    if l+r==0:continue
                    paid+=q-half if blocks[i][1] else lost_middle(l,r)
                need(paid>=needed,word,paid,needed)
        a,d,f,z=sizes
        if min(a,z)<2:continue
        e,b=int(a==3),int(z==3)
        for linked in (0,1):
            total=split(e,b,linked)+beta-sum(losses[n] for n in sizes)
            if total>R:
                if not e:
                    need(d==f==3 and blocks[0]==(1,0,1))
                    need(total-2*s<=R and (linked or total-reserve<=R))
                elif d==f==3:
                    need(not b and blocks[-1]==(1,0,1))
                    need(total-2*s-lost_middle(1,0)<=R)
                elif z==2 and d==3:
                    need(f==2)
                    if word[6]:
                        extra=2*q-isolated(1,True)-isolated(0,True)
                    else:extra=q-2*half
                    need(total-extra<=R)
                else:need(sorted([d,f])==[2,3] and total-2*s<=R)
            count['short split opposite']+=1
    # Two separated letters can each have two arrivals if opposite,
    # and at most one otherwise. Consecutive letters have no z term.
    top=max(3+2*per+cover+isolated(l,True)+isolated(r,True)
            for l,r in product(range(3),repeat=2))
    c=Q(9,4)+(0 if cover else half)
    for full in product((0,1),repeat=4):
        if all(full):continue
        total=0
        for i in range(4):
            if full[i]:
                total+=regular
                continue
            l,r=full[i-1],full[(i+1)%4]
            options=[top,base-h+c,3+2*c]
            if l+r<2:options.append(base+c)
            for e,b,linked in product((0,1),repeat=3):
                if (e>=l and b>=r) or (e>=r and b>=l):options.append(split(e,b,linked))
            total+=max(options)
        need(total<=4*R)
        count['short regular corners']+=1


def paired_faces(boost=0,middle=False):
    # Count requests and sectors with the prices scaled by 16.
    fee=13+2*boost
    single=34+boost
    R=204 if middle else 210
    B=91+boost-6*middle
    T=124
    U=98
    G=138
    Q0=56 if middle else 68
    need(B+U+single-R==fee and Q0+U+single<=R)
    need(G+single+fee<=R and 48+2*(single+fee)<=R)
    need(5*(2*B+T-R+fee)<=3*R)
    # Two opposite ordinary apices, each with two adjacent failed
    # exterior sides. At an end record a debt only in the presence of
    # a special center. If both centers occur, two regular allowances
    # are free. Otherwise a single can pay its mate.
    for left,right in product((0,1),repeat=2):
        for first,second in product((0,1),repeat=2):
            for d0,d1,d2,d3 in product((0,1),repeat=4):
                if d0+d1 and not left:continue
                if d2+d3 and not right:continue
                if d0+d2 and not first:continue
                if d1+d3 and not second:continue
                if left and right:
                    need(fee*(d0+d1+d2+d3)<=2*G)
                else:
                    need(d0+d2<=1 and d1+d3<=1)
                count['paired exterior requests']+=1


if __name__=='__main__':
    defects()
    marks()
    opposite_cuts()
    for h in [Q(4),Q(9,2)]:price(h,True)
    for h in [Q(11),Q(17),Q(37)]:price(h,False)
    for h in [Q(11),Q(17),Q(37)]:price(h,False,True)
    for h in [Q(4),Q(9,2)]:price(h,True,True,True)
    for h in [Q(11),Q(31,2)]:price(h,False,True,True)
    missing_ray(Q(9,2),True)
    for h in [Q(11),Q(31,2)]:missing_ray(h,False)
    free_ends(Q(9,2),True)
    for h in [Q(11),Q(31,2)]:free_ends(h,False)
    for h in [Q(11),Q(31,2)]:two_losses(h)
    linked_ends(Q(9,2),True,True,True)
    for h in [Q(11),Q(31,2)]:linked_ends(h,False,middle=True)
    middle_flags()
    ring_costs(Q(9,2),True)
    for h in [Q(11),Q(31,2)]:ring_costs(h,False)
    short_prices(Q(9,2),True)
    for h in [Q(11),Q(31,2)]:short_prices(h,False)
    paired_faces(1,True)
    linked_ends(Q(9,2),True,True)
    linked_ends(Q(9,2),True)
    for h in [Q(11),Q(31,2)]:linked_ends(h,False)
    paired_faces(1)
    paired_faces()
    print('symbolic local checks',dict(count))

"""Independent finite check of the augmented coset proof for 210..266.

The proof in Lean can use only the worst s and the two end values of r.
Here we solve the price by rational arithmetic and try each admissible
integer s,r directly. No search for geometric configurations is used.
"""
from collections import Counter
from fractions import Fraction as Q
from audit_sparse import gap
from audit_density import overlap
from audit_diagonal import diagonal
from audit_fold import peak

if not __debug__:
    raise ValueError('verification requires assertions')


def check(n, k, count, minima):
    m = n-k
    extra = 2 if n % 3 == 0 else 0
    if m >= (161 if n<213 else 204) and Q(k+4,m-4) <= Q(15,64):
        count['uniform'] += 1
        return
    price = 86*(n-extra)-626 if n<264 else 87*(n-extra)-630
    if n<=260:
        J9=Q(191*(n-extra),2)-697
        # ceil((8 J9 + 2(n-4-delta))/9). Rounding down would be unsafe.
        price=-((-8*J9-2*(n-4-extra))//9)
        assert price==(766*(n-extra)-5576)//9
    if n<228 and m<=185:
        rate=Q(-((3675-414*m)//50),15)
    elif m > 220:
        rate = Q(2*m,3)
    elif m > 165:
        rate = Q(3*m-33,5)
    else:
        rate = Q(3*m-23,5)
    assert Q(24,rate+8) <= Q(4,5)
    lower = max(0, k*m-k*(k-1))
    cost = lambda x: Q(8*m*k,9)+x+Q(8,rate+8)*(m*(m-1)-x)
    if n<255:price=84*(n-extra)-616
    if n<249:price=-((5488-742*(n-extra))//9)
    if n<246:price=-((5480-740*(n-extra))//9)
    if n<243:price=-((5384-734*(n-extra))//9)
    if n<240:price=-((5320-730*(n-extra))//9)
    if n<237:price=-((5224-718*(n-extra))//9)
    if n<234:price=-((5192-710*(n-extra))//9)
    if n<231:price=-((5136-702*(n-extra))//9)
    if n<225:price=-((5056-694*(n-extra))//9)
    if n<222:price=-((5008-682*(n-extra))//9)
    if n<219:price=-((4976-674*(n-extra))//9)
    if n<216:price=-((4832-662*(n-extra))//9)
    if n<213:price=-((4816-658*(n-extra))//9)
    if n<258 and (n>=255 or k>=55):
        # Eliminate g+v before the internal g is bounded by x-lower.
        price=Q(377*(n-extra),4)-692 if n<255 else Q(379*(n-extra),4)-694
        if n<249:price=Q(185*(n-extra),2)-685
        if n<246:price=Q(369*(n-extra),4)-684
        if n<243:price=Q(183*(n-extra),2)-672
        if n<240:price=91*(n-extra)-664
        if n<237:price=Q(179*(n-extra),2)-652
        if n<234:price=Q(177*(n-extra),2)-648
        if n<231:price=Q(175*(n-extra),2)-641
        if n<225:price=Q(173*(n-extra),2)-631
        if n<222:price=85*(n-extra)-625
        if n<219:price=84*(n-extra)-621
        if n<216:price=Q(165*(n-extra),2)-603
        if n<213:price=82*(n-extra)-601
        def cost(x):
            return k*m+Q(9*x,8)-Q(n-4-extra,8)-Q(x-lower,16)+9*(m*(m-1)-x)/(rate+8)
    if cost(lower) > price:
        count['price'] += 1
        minima['price'] = min(minima['price'],(cost(lower)-price,n,k))
        return
    # Maximize the number of missing pairs by binary search. Record the
    # internal nontriple allowance separately from the overall slack.
    count['remaining'] += 1
    all_bad = 2*(n-4-extra)
    low, high = lower, k*m+all_bad+1
    while high-low > 1:
        z = (low+high)//2
        if cost(z) <= price:
            low = z
        else:
            high = z
    d = m+low
    g = min(low-lower,all_bad)
    tail=7 if 252<=n<255 else 8
    M = (130 if n<246 else 133 if n<252 else 128 if n==252 else 129 if n<255 else 130 if n==255 else 131 if n<258 else 132 if n<=260 else 133)-k
    if n<243:M=(131 if k<=54 else 129)-k
    if n<240:M=min((117 if n<213 else 119 if n<216 else 121 if n<219 else 124 if n<222 else 125 if n<225 else 128 if n<231 else 130 if n<234 else 132 if n<237 else 135)-k,(m-9)//2)
    assert 2*M < m-tail and m >= (157 if n<213 else 161 if n<219 else 164 if n<225 else 167 if n<228 else 170 if n<231 else 172 if n<234 else 174 if n<237 else 175 if n<240 else 179 if n<243 else 182 if n<246 else 186 if n<252 else 191) and (10 if n<216 else 13 if n<219 else 16 if n<222 else 19 if n<225 else 22 if n<228 else 25 if n<231 else 28 if n<234 else 31 if n<237 else 34 if n<240 else 37 if n<243 else 40 if n<246 else 43 if n<249 else 44) <= k <= 64
    for x in range(m+1):
        one = x*(m-x)
        two = one-(2*k+2)*(m-x)
        count['translations'] += 1
        if M < x < m-tail:
            result = max(one-d,two-g)
            if result<=0:
                assert n<=254,(n,k,x,d,g)
                if n<228:
                    delta,b=peak(n,k,x,d,g)
                    count['folded']+=1
                elif n<240:
                    delta,b,tight=diagonal(n,k,x,d,g)
                    count['tight' if tight else 'wide']+=1
                else:delta,b=overlap(n,k,x,M,d,g) if n<252 else gap(n,k,x)
                if n<252:count['density']+=1
                minima['orbit']=min(minima['orbit'],(delta,n,k,x,b))
                count['orbit exclusions']+=1
                continue
            minima['gap'] = min(minima['gap'], (result,n,k,x))
    per = m-tail-d//m-k-1
    limit=6 if n<240 else 5 if n<=242 and k<=54 else 6 if n<252 else 5
    assert per > 0 and g//per <= limit
    assert d < (m-limit)*(m-2*limit)
    for s in range(limit+1):
        u = m-s
        ell = k+s
        if n<240:
            # Keep both ordered cross rectangles in the energy bound.
            V=(6*(d-2*s*(u-s))+4*u*M)//(9*(u-M))
            base=u*ell-ell*ell-9*u-3*ell+13
            end=min(base,base+V*(2*u-3*ell-3-2*V))
            assert V>0 and end>0
            minima['endpoint']=min(minima['endpoint'],(end,n,k,s,V))
        for r in range(u*M//(u-M)+1):
            count['outliers and holes'] += 1
            if n<252:
                # Cauchy on the two kinds of completion. Minimize over
                # the interval of permitted failure counts, with no tangent.
                B=d-2*s*(u-s)
                if B<0:continue
                if r and (u+r)*B<=u*u*r and u*u*r*r*(u-M)>2*r*u*u*B-(u+r)*B*B:
                    continue
                count['energy survivors']+=1
                if n<240:assert r<=V
                else:assert r*9*(m-limit-M)<=6*d+4*m*M
            # Independent elimination. T(B) may lose D_B. Triple lines
            # involving the outsiders pay through t_2 and t_4 of the
            # augmented set. Drop the nonpositive -(3z-f)/2.
            six = u*u-r*(u-r)+Q(3,2)*((u+r)*(1+ell)+ell*(ell-1)-3)
            diff = 2*(n*(n-3)+2-six)
            assert diff > 0,(n,k,s,r,diff)
            minima['reinsertion'] = min(minima['reinsertion'],(diff,n,k,s,r))
            if n>=252:assert r <= (m-5)*M//(m-5-M)
    if n<240:return
    R = (m-5)*M//(m-5-M)
    base = m*k-k*k-9*m-3*k+13
    if n<252:
        R=(6*d+4*m*M)//(9*(m-limit-M))
        base+=6*min(0,n-4*k-6)
    else:
        assert n-4*k+6-10 >= 0
    end = min(base, base+R*(2*m-3*k-3-5*limit-2*R))
    assert end > 0
    minima['endpoint'] = min(minima['endpoint'],(end,n,k,R))


if __name__ == '__main__':
    minima = {key:(10**30,) for key in ('price','gap','orbit','reinsertion','endpoint')}
    counts = Counter()
    for n in range(210,267):
        for k in range(4,n-(156 if n<213 else 160)):
            check(n,k,counts,minima)
    print('PASS',dict(counts))
    for key, result in minima.items():
        print('least',key,*result)

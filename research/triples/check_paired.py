"""Endpoint inequalities for the paired exterior requests at 240..248.

Masks describe only the six rays at one regular vertex. A symbol for a
possible request permits a cheaper request or no request instead.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb
from itertools import product
from check_corners6 import bit
from check_282_cap import require


def regular_masks(R,G,T,U,B,c,big,beta,fee,cover):
    counts=Counter()
    for f in range(1,64):
        sectors=f.bit_count()
        if sectors<2:continue
        for x in range(64):
            mark=[any(bit(f,j) for j in (i-1,i)) or any(bit(x,j) for j in (i-1,i,i+1)) for i in range(6)]
            g=6-sum(mark)
            cost=R if not x else [3,U,T,G][g]
            rates=[]
            for i in range(6):
                if not bit(f,i):continue
                for ray,sign in [(i,-1),(i+1,1)]:
                    if bit(x,ray) and not bit(f,i+sign):
                        rates.append(B)
                    elif not bit(x,ray) and bit(x,ray+sign) and not (bit(f,i+sign) or bit(f,i+2*sign)):
                        rates.append(big if bit(f,i+3*sign) else c+fee)
                    else:
                        rates.append(beta/2)
            require(len(rates)==2*sectors)
            room=sectors*R-cost-sum(rates)
            require(room>=0,f,x,room)
            # With at least three failures reserve a fee per possible
            # double. With two opposite failures a single unused side
            # suffices for up to four debts. Test any choice of side.
            if cover and sectors>=3:
                require(room>=rates.count(big)*fee,f,x,room)
                counts['many sectors']+=1
            if sectors==2 and any(bit(f,i) and bit(f,i+3) for i in range(3)):
                if cover:
                    for rate in rates:require(room+rate-beta/2>=4*fee,f,x,room)
                    counts['opposite sectors']+=1
                elif not x:require(room>=3)
            counts['regular masks']+=1
    return dict(counts)


def account(H,cover,boost=False,middle=False):
    q=H/2 if cover else (H-2)/2
    s=(H-3 if cover else H-5)/4
    r=q-s
    R=3+2*(H-2)+cover+q+r
    if middle:R-=Q(3,8) if cover else Q(3,2)
    G=3+3*(H-2)/2+r
    T=H+1+q
    U=3+(H-2)/2+r
    gap=G-T
    beta=Q(5,2) if boost else Q(19,8) if cover else r+6
    P=R-G
    B=P+beta/2
    D=(3*P+beta)/4
    F=1+4*G-3*R-beta
    Q0=1-R+G+T/2-beta-F
    if middle and not cover:Q0+=Q(3,4)
    d=2*Q0+T-R+(Q(3,2) if middle and not cover else 0)
    c=Q(35,16) if boost else Q(17,8) if cover else D-Q(9,2)
    if middle and not cover:c=beta/2
    big=2*D-c
    fee=Q(15,16) if boost else Q(13,16) if cover else 0
    eta=beta/2-gap
    extra=0 if cover else Q(3,2)
    split=3+3*(H-2)/2+cover+q+r/2+extra
    A=1+G+T-F
    B1=1-R+2*G-F
    require(0<=eta<=s and r<=q and 3<=U<=T<=G<=R and G+beta/2+eta<=R)
    require(B>=D>=beta/2 and B>=Q0>=beta/2 and d>=0)
    require(big>=c+fee>=c>=beta/2)
    require(2*(big+c)==4*D and 1+G-4*D==F)
    require(A>=max(B1,G) and A+T/2>=2*max(B1,G))
    require(1-R+2*G-2*B==F and 1-R+G+T/2-Q0-beta<=F and 1-R+T-beta<=F)
    for f in range(2,5):
        require(1-f*R+max(G,T/2+2*beta,4*beta)+f*d<=F)
    require(R>=3+2*(c+fee) and R>=G+c+fee and R>=T+c+fee+beta/2)
    require(G+Q0<=R and G+B==R+beta/2 and T+B==R+eta)
    require(U+Q0+c<=R and U+B+c<=R+fee)
    require(2*B+T-R<=min(3*R/5,G) and 2*fee<=3*R/5)
    require(G>=4*fee and 3+4*fee<=G)
    if cover:
        require(H==Q(9,2) and Q0+U+c<=R and 2*s<=q)
        # Three or four failed exterior sides. Each single request
        # may take a fee from the ordinary center itself.
        for mask in product((0,1),repeat=4):
            if sum(mask)<3:continue
            rates=[mask[i]+mask[i-1] for i in range(4)]
            require(1-sum((c-fee if a==1 else big)*a for a in rates)<=F)
    else:
        require(11<=H<=Q(31,2) and 3+r/2<=q and 8*s>=6*s+3)
    # Two missing G letters and the opposite corner with one A.
    require(H+1+cover+2*r<=R-beta and split+2*eta<=R)
    require(split+beta/2+eta-min(gap,2*s)<=R)
    if not middle:require(split+beta/2<=R and G<=R-beta)
    require(split+beta/2+eta-q+r/2<=R)
    require(G-U>=beta and 3*gap>=beta and 2*(gap+s)>=beta)
    require(2*(gap+q-r/2-extra)>=beta and 2*gap+2*s>=beta)
    require(split-q+r/2+beta-gap<=R)
    # At a single missing middle take both free ends, or take one
    # and use the intervening split. With the A on the isolated side
    # the other free end is available after all.
    need=beta-gap-2*s-(q-r-extra)
    require(need<=2*s)
    if middle:
        # At a split intervening vertex that pays both obligations,
        # the isolated letter has no arrival when its end is not A.
        require(split-extra+need<=R)
        require(split-extra-r/2+2*eta+need<=R)
        require(split-extra-q+beta/2+eta+need<=R)
    else:
        require(split-extra+2*eta+need<=R)
        require(split-extra-q+r/2+beta/2+eta+need<=R)
        require(split-extra+beta/2+eta<=R and split-extra-q+r/2+beta<=R)
    require(2*eta<=gap)
    counts=regular_masks(R,G,T,U,B,c,big,beta,fee,cover)
    alpha=8*R+2*F
    def deduction(i):
        return alpha*comb(i,2)-i*(i-1)-2*i*(A+max(G,B1))+8*R*(i-3)
    if cover:
        if middle:require(alpha==Q(183,2) and 4*alpha+24*R==672)
        else:require(alpha==(Q(369,4) if boost else Q(185,2)) and 4*alpha+24*R==685-boost)
        require(deduction(4)>=360 and deduction(5)>=750)
        require(alpha-2>=75 and 8*R>=2*(A+max(G,B1)))
        print('cover, four- and five-point deductions',deduction(4),deduction(5),counts)
    else:
        require(alpha==19*H-12-3*middle and 4*alpha+24*R==142*H-90-48*middle)
        z=max(min((82-18)*m,248-4-18*m) for m in range(1,249))
        slack=min(deduction(i)-i*(z+(496 if 2*(i-2)>18 else 0)) for i in range(4,54))
        require(z==190 and slack>0)
        print('six directions, H and rich-line margin',H,slack,counts)


if __name__=='__main__':
    account(Q(9,2),True,True,True)
    for h in (Q(11),Q(31,2)):account(h,False,middle=True)
    account(Q(9,2),True,True)
    account(Q(9,2),True)
    for h in (Q(11),Q(31,2)):account(h,False)

"""Exact affine and six-ray checks for the regular quadrilateral saving.

A bit specifies a failed sector or an exceptional ray at one corner.
The masks do not represent choices of point configurations.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb
from itertools import product
from check_corners6 import bit
from check_282_cap import require


def masks(R,G,T,U,B,c,big,beta,fee,drop,few):
    counts=Counter()
    for f in range(1,64):
        sectors=f.bit_count()
        if sectors<2:continue
        for x in range(64):
            mark=[any(bit(f,j) for j in (i-1,i)) or any(bit(x,j) for j in (i-1,i,i+1)) for i in range(6)]
            g=6-sum(mark)
            # With just three forced letters the two failed
            # sectors are adjacent, leaving a consecutive block.
            if g==3:require(any(all(not mark[(i+j)%6] for j in range(3)) for i in range(6)))
            cost=max(G,few) if not x else [3,U,T,G][g]
            rates=[]
            count=0
            for i in range(6):
                if not bit(f,i):continue
                if not (bit(x,i) or bit(x,i+1)):count+=3
                elif not (bit(x,i) and bit(x,i+1)):count+=1
                for ray,sign in [(i,-1),(i+1,1)]:
                    if bit(x,ray) and not bit(f,i+sign):
                        rates.append(B)
                    elif not bit(x,ray) and bit(x,ray+sign) and not (bit(f,i+sign) or bit(f,i+2*sign)):
                        rates.append(big if bit(f,i+3*sign) else c+fee)
                    else:
                        rates.append(beta/2)
            require(len(rates)==2*sectors)
            # Reserve three drops with two regular neighbors at the
            # failed sector, one with just one regular neighbor.
            room=sectors*R-cost-sum(rates)-drop*count
            require(room>=0,f,x,count,room)
            if sectors>=3:
                require(room>=rates.count(big)*fee,f,x,room)
            if sectors==2 and any(bit(f,i) and bit(f,i+3) for i in range(3)):
                for rate in rates:require(room+rate-beta/2>=4*fee,f,x,count,room)
                if not x:require(room>=3)
            counts['multiple']+=1
            if count:counts['with a regular side']+=1
    return counts


def account(H,cover):
    q=H/2 if cover else (H-2)/2
    s=(H-3 if cover else H-5)/4
    r=q-s
    R0=3+2*(H-2)+cover+q+r-(Q(3,8) if cover else Q(3,2))
    drop=Q(1,4) if cover else Q(3,2)
    R=R0-drop
    G=3+3*(H-2)/2+r
    T=H+1+q
    U=3+(H-2)/2+r
    h=G-T
    beta=Q(5,2) if cover else r+6
    P=R-G
    B=P+beta/2
    D=(3*P+beta)/4
    F=1+4*G-3*R-beta
    Q0=Q(3) if cover else beta/2+Q(3,16)
    d=Q(5,4) if cover else Q(3,8)
    c=Q(35,16) if cover else beta/2
    big=2*D-c
    fee=Q(15,16) if cover else 0
    eta=beta/2-h
    extra=0 if cover else Q(3,2)
    C=3+3*(H-2)/2+cover+q+r/2+extra
    A=1+G+T-F
    B1=1-R+2*G-F
    require(0<=eta<=s and 2*eta<=h and r<=q and 3<=U<=T<=G<=R and G+beta/2+eta<=R)
    require(B>=D>=beta/2 and B>=Q0>=beta/2 and d>=2*Q0+T-R)
    require(big>=c+fee>=c>=beta/2)
    require(2*(big+c)==4*D and 1+G-4*D==F)
    require(A>=max(B1,G) and A+T/2>=2*max(B1,G))
    require(1-R+2*G-2*B==F and 1-R+G+T/2-Q0-beta<=F and 1-R+T-beta<=F)
    for f in range(2,5):
        require(1-f*R+max(G,T/2+2*beta,4*beta)+f*d<=F)
    require(R>=3+2*(c+fee) and R>=G+c+fee and R>=T+c+fee+beta/2)
    require(G+Q0<=R and G+B==R+beta/2 and T+B==R+eta)
    require(U+Q0+c<=R and U+B+c<=R+fee)
    require(2*B+T-R<=G and max(drop,2*B+T-R+fee,2*fee)<=3*R/5)
    require(G>=4*fee and 3+4*fee<=G and G-U>=beta)
    if cover:
        require(H==Q(9,2) and Q0+U+c<=R and 2*s<=q)
        for mask in product((0,1),repeat=4):
            if sum(mask)<3:continue
            rates=[mask[i]+mask[i-1] for i in range(4)]
            require(1-sum((c-fee if a==1 else big)*a for a in rates)<=F)
    else:
        require(11<=H<=Q(31,2) and 3+r/2<=q and 8*s>=6*s+3)
    few=H+1+cover+2*r
    counts=masks(R,G,T,U,B,c,big,beta,fee,drop,few)
    # Link: pay for one missing middle. The isolated end of the
    # intervening split might receive a proposal, the pair accepts.
    L=beta+drop-h-2*s-(q-r-extra)
    a=C-extra+L-2*s
    z=C-extra+L-r/2
    require(a<=C<=R and z<=R and C-r/2-extra<=R)
    # Regular quadrilateral. With a full neighbor, the neighboring
    # split receives its proposal. With two, both savings apply.
    require(max(few,T+c+fee,3+2*(c+fee),C-q+r/2)<=R0-4*drop)
    require(max(G+c+fee,C,R-q+r/2)<=R0-2*drop)
    require(2*(R-G-Q0)>=drop)
    # Opposite a special center, at most two G or three consecutive.
    require(max(few+beta-h,few+beta/2+eta,G+beta/2+eta)<=R)
    # Four G opposite a special center.
    target=beta+drop
    one=r/2+extra
    require(min(G,2*(G-U),G-U+h,4*h,3*h+q-r,3*h+q-one,3*h+2*s)>=target)
    require(min(2*h+4*s,2*(h+q-r/2),2*(h+q-one)+2*s)>=target)
    require(h+q-r+4*s>=target)
    # Opposite split. If the isolated end does not propose, a
    # single additional loss at an interior block suffices.
    accept=q-r/2
    no_e=max(2*eta,beta/2+eta-accept)
    require(max(z,C)+no_e-min(h,2*s)<=R)
    require(C-extra-r/2+no_e<=R)
    require(C+beta<=R+G-U)
    # Both ends A imply a lost interior letter. Just the isolated
    # end A may leave a length-two unproposed flag at Y.
    twoA=C+beta-accept
    oneA=C+beta/2+eta
    require(max(oneA,twoA)-min(2*h,G-U,h+2*s)<=R)
    require(oneA-min(h+q-r,h+2*(q-one),2*s+(0 if cover else min(q-3,2*s,q-one)))<=R)
    alpha=8*R+2*F
    def deduction(i):
        return alpha*comb(i,2)-i*(i-1)-2*i*(A+max(G,B1))+8*R*(i-3)
    if cover:
        require(alpha==91 and 4*alpha+24*R==664)
        require(deduction(4)>=360 and deduction(5)>=750)
        require(alpha-2>=75 and 8*R>=2*(A+max(G,B1)))
        print('cover, deductions',deduction(4),deduction(5),dict(counts))
    else:
        require(alpha==19*H-18 and 4*alpha+24*R==142*H-186)
        allowance=max(min((82-18)*m,248-4-18*m) for m in range(1,249))
        slack=min(deduction(i)-i*(allowance+(496 if 2*(i-2)>18 else 0)) for i in range(4,54))
        require(allowance==190 and slack>=62)
        print('six directions, H and margin',H,slack,dict(counts))


if __name__=='__main__':
    account(Q(9,2),True)
    for h in (Q(11),Q(31,2)):account(h,False)

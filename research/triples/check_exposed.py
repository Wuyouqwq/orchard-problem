"""Ordinary transfers, simultaneous sides and exposed two-letter blocks.

All rates are affine between the two six-direction endpoints. The checks
compare each permitted affine expense with its available allowance.
"""
from fractions import Fraction as Q
from math import comb
from itertools import product
from check_corners6 import bit
from check_282_cap import require


def ordinary_edges():
    # Label the rays taking a transfer, at an ordinary with >=2
    # failures. A triangular sector allows one transferred edge.
    count=0
    for f in range(16):
        if f.bit_count()<2:continue
        for a in range(16):
            occupied=lambda i: (a>>(i%4))&1
            failed=lambda i: (f>>(i%4))&1
            if any(occupied(i) and failed(i)==failed(i-1) for i in range(4)):continue
            if any(not failed(i) and occupied(i)+occupied(i+1)>1 for i in range(4)):continue
            require(a.bit_count()<=4-f.bit_count())
            count+=1
    return count


def masks(R,G,T,U,B,c,big,beta,Q0,drop,few,cover,twins,paired):
    count=0
    for f in range(1,64):
        sectors=f.bit_count()
        if sectors<2:continue
        for x in range(64):
            g=sum(not (bit(f,i-1) or bit(f,i) or bit(x,i-1) or bit(x,i) or bit(x,i+1))
                  for i in range(6))
            cost=(G if g==3 else few) if not x else [3,U,T,G][g]
            for i in range(6):
                if not bit(f,i):continue
                exceptional=bit(x,i)+bit(x,i+1)
                rates=[]
                for ray,step in [(i,-1),(i+1,1)]:
                    if bit(x,ray) and not bit(f,i+step):
                        rate=Q0 if bit(x,ray+step) else B
                    elif not bit(x,ray) and bit(x,ray+step) and not (bit(f,i+step) or bit(f,i+2*step)):
                        rate=big if bit(f,i+3*step) else c
                        if exceptional==1:rate-=drop
                    else:rate=0
                    rates.append(max(beta/2,rate))
                # With two regular sides and i apex requests paid,
                # take the larger of the full and special allowances.
                cost+=sum(rates)
                if exceptional==0:cost+=max(3*drop-beta,2*drop-beta/2,0 if twins else drop)
                if twins and exceptional==2 and rates==[B,B]:cost-=Q(3 if paired else 1,4)
                if exceptional==1:cost+=drop
            if not x and sectors==2 and any(bit(f,i) and bit(f,i+3) for i in range(3)):
                if not cover:cost+=3
            require(cost<=sectors*R,f,x,cost)
            count+=1
    return count


def account(H,cover,twins=False,paired=False):
    require(not paired or twins)
    require(not twins or cover)
    q=H/2 if cover else (H-2)/2
    s=(H-3 if cover else H-5)/4
    r=q-s
    R0=3+2*(H-2)+cover+q+r-(Q(3,8) if cover else Q(3,2))
    drop=Q(7,8) if paired else Q(5,8) if twins else Q(1,2) if cover else Q(3,2)
    R=R0-drop
    G=3+3*(H-2)/2+r
    T=H+1+q
    U=3+(H-2)/2+r-cover*Q(3,2)
    h=G-T
    beta=Q(33,8) if paired else Q(31,8) if twins else Q(7,2) if cover else r+9
    B=R-G+beta/2
    D=(3*(R-G)+beta)/4
    F=1+4*G-3*R-beta
    Q0=1-R+G+T/2-beta-F
    d=Q(1,2) if cover else 0
    c=Q(31,16) if paired else Q(33,16) if twins else Q(9,4) if cover else r/2+3
    big=2*D-c
    eta=beta/2-h
    K=T if cover else H+1+2*r
    tau=Q(3,4) if cover else Q(3)
    P=0 if cover else 3
    I=P+r/2-tau
    L=Q(3,2) if paired else 1 if twins else Q(1,2) if cover else Q(3)
    link=Q(5,8) if paired else Q(1,8) if twins else 0 if cover else Q(3,2)
    E=3+3*(H-2)/2+cover+q
    C0=E+max(P,L-s*paired)
    C1=E+max(I,L+r/2-tau-((2+paired)*s if twins else 0))
    A=1+G+T-F
    B1=1-R+2*G-F
    accept=q-r/2
    require((beta/2 if twins else h)>=eta and eta>=0 and B>=max(Q0,beta/2) and Q0>=0)
    require(d>=2*Q0+T-R and 1-R+G+T/2-beta-Q0==F)
    require(big>=c and big+c==2*D and 1+G-4*D==F)
    require(A>=max(B1,G) and A+T/2>=2*max(B1,G))
    require(1-R+2*G-2*B==F and 1-R+T-beta<=F)
    for f in range(2,5):
        require(1-f*R+max(G,T/2+2*beta,2*beta)+f*d<=F)
        require(1-f*R+max(G,T/2+beta,2*beta)+f*(d+2*eta)<=F)
    require(2*B+T-R<=min(G,3*R/5) and drop<=3*R/5)
    # One mixed end. Charge at most I on a sole G next to a
    # full interior neighbor. The opposite corner can face type A.
    require(max(3+B+c,U+Q0+c,U+B+c-h,3+(H-2)/2+I+B+c)<=R)
    require(not cover or (U+B+c<=R and K+(0 if paired else link)+beta<=R))
    require(cover or r/2<=tau)
    require(max(T+c+eta,T-s+c+beta/2,U+c+beta/2)<=R)
    require(G+B==R+beta/2 and T+B==R+eta)
    count=masks(R,G,T,U,B,c,big,beta,Q0,drop,K,cover,twins,paired)
    if twins:
        charge=Q(3 if paired else 1,4)
        require(B-max(Q0,beta/2)>=charge and charge<=min(G,3*R/5))
        require(max(G+c,3+2*c)+drop<=R and 2*eta<=G)
    # Savings at a full opposite corner. The endpoints of a
    # deficient interval are both next to a full block.
    target=beta+drop
    i2=I+r/2-tau
    exposed=min(accept,q-I,q-i2)
    require(max(I,P+r/2-tau)==I and exposed>=0)
    require(min(G,2*(G-U),G-U+2*h,G-U+h+s,4*h+(1+paired)*exposed,3*h+2*exposed)>=target)
    require(min(2*(h+accept)+link,2*(h+q-I)+2*s,2*(h+q-i2))>=target)
    require(h+2*s+q-i2+L>=target)
    require(h+4*s+q-2*(r/2-tau)+(Q(3 if paired else 1,4) if twins else 0)>=target)
    # Regular corners. A link on two opposite letters costs at most
    # 3/2 in addition to K and requires no exceptional neighbor.
    require(max(K+link,T if paired else T+c,3+2*c,C1-accept)<=R0-4*drop)
    require(max(G+c,T+c,C1,C0-accept)<=R0-2*drop and max(C0,C1)<=R)
    require(2*(R-G-Q0)>=drop)
    # At most two letters opposite the special center, with a
    # possible shared-apex link on two opposite letters only.
    require(max(K+link+2*eta,K+link+beta-G+U)<=R)
    require(H+1+cover+2*I+link+beta-h<=R)
    require(max(T,H+1+cover+I+P)+beta/2+eta<=R)
    require(H+1+cover+I+P+link+beta/2+eta-min(h,q-I)<=R)
    require(G+beta/2+eta-min(h,accept)<=R and U+beta<=R)
    # A split with a very deficient end, then both interior cases.
    require(max(C1+beta,C0+beta-accept,C0+beta-h)-G+U<=R)
    pair=C1+beta-accept
    left=C1+beta-h
    right=C0+beta-h-accept
    neither=C0+2*eta
    cost=max(pair,left,right,neither)
    if paired:
        require(H+1+cover+4*I+link+beta-h<=R)
        require(H+1+cover+4*I+link+beta/2+eta<=R)
        require(cost-min(G-U,2*h+link,h+q-2*I,h+accept)<=R)
        require(neither-2*h<=R)
    else:
        require(cost-min(2*h,G-U,h+2*s,h+accept,h+2*q-I-P,h+q-I)<=R)
    require(max(left,right,neither)-(q-I)-2*s<=R)
    require(cover or max(right,neither)-P-(q-I)<=R)
    if twins:
        require(max(left,right,neither)-(q-I)<=R)
        require(2*(h+q-I)>=target)
    else:require(not cover or max(right,neither)<=R)
    alpha=8*R+2*F
    def deduction(i):
        return alpha*comb(i,2)-i*(i-1)-2*i*(A+max(G,B1))+8*R*(i-3)
    if paired:
        require(alpha==Q(173,2) and 4*alpha+24*R==631)
        require(deduction(4)==344 and deduction(5)==Q(1425,2))
        require(alpha-2>=71 and 8*R>=2*(A+max(G,B1)))
        require(4*54<=344 and 160*54<=71*136)
        print('opposite cuts, deductions',deduction(4),deduction(5),count)
    elif twins:
        require(alpha==Q(175,2) and 4*alpha+24*R==641)
        require(deduction(4)==346 and deduction(5)==719)
        require(alpha-2>=71 and 8*R>=2*(A+max(G,B1)))
        require(4*54<=346 and 160*54<=71*136)
        print('two-sided cover, deductions',deduction(4),deduction(5),count)
    elif cover:
        require(alpha==Q(177,2) and 4*alpha+24*R==648)
        require(deduction(4)>=354 and deduction(5)>=730)
        require(alpha-2>=73 and 8*R>=2*(A+max(G,B1)))
        require(4*54<=354 and 160*54<=73*136)
        print('cover, deductions',deduction(4),deduction(5),count)
    else:
        require(alpha==19*H-24 and 4*alpha+24*R==142*H-210)
        allowance=max(min((82-18)*m,233-4-18*m) for m in range(1,234))
        slack=min(deduction(i)-i*(allowance+(466 if 2*(i-2)>18 else 0)) for i in range(4,54))
        require(allowance==175 and slack>=38)
        print('six directions, H and margin',H,slack,count)


if __name__=='__main__':
    print('possible ordinary transfers',ordinary_edges())
    account(Q(9,2),True)
    account(Q(9,2),True,twins=True)
    account(Q(9,2),True,twins=True,paired=True)
    for h in (Q(11),Q(31,2)):account(h,False)

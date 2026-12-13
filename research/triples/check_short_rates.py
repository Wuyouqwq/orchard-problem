"""Short rejections at isolated letters, both accounts, checked over the rationals.

A bit specifies a failed sector or an exceptional ray at one corner.
The masks do not represent choices of point configurations.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb
from check_corners6 import bit
from check_282_cap import require


def masks(R,G,T,U,B,c,big,beta,Q0,drop,few):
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
            cost=(G if g==3 else few) if not x else [3,U,T,G][g]
            rates=[]
            count=0
            for i in range(6):
                if not bit(f,i):continue
                if not (bit(x,i) or bit(x,i+1)):count+=3
                elif not (bit(x,i) and bit(x,i+1)):count+=1
                regular=not(bit(x,i)or bit(x,i+1))
                for ray,sign in [(i,-1),(i+1,1)]:
                    if bit(x,ray) and not bit(f,i+sign):
                        rates.append((max(Q0,beta/2)) if bit(x,ray+sign) else B)
                    elif not bit(x,ray) and bit(x,ray+sign) and not (bit(f,i+sign) or bit(f,i+2*sign)):
                        rate=big if bit(f,i+3*sign) else c
                        rates.append(max(beta/2,rate-int(regular)*drop))
                    else:
                        rates.append(beta/2)
            require(len(rates)==2*sectors)
            # With two regular neighbors the apex requests above
            # release one drop each at the other endpoint.
            room=sectors*R-cost-sum(rates)-drop*count
            require(room>=0,f,x,count,room)
            if not x and sectors==2 and any(bit(f,i) and bit(f,i+3) for i in range(3)):
                require(room>=3)
            counts['multiple']+=1
            if count:counts['with a regular side']+=1
    return counts


def account(H,cover):
    q=H/2 if cover else (H-2)/2
    s=(H-3 if cover else H-5)/4
    r=q-s
    R0=3+2*(H-2)+cover+q+r-(Q(3,8) if cover else Q(3,2))
    drop=Q(1,2) if cover else Q(3,2)
    R=R0-drop
    G=3+3*(H-2)/2+r
    T=H+1+q
    U=3+(H-2)/2+r-cover*Q(3,2)
    h=G-T
    beta=Q(3) if cover else r+Q(15,2)
    B=R-G+beta/2
    D=(3*(R-G)+beta)/4
    F=1+4*G-3*R-beta
    Q0=1-R+G+T/2-beta-F
    d=Q(1,2) if cover else 0
    c=Q(9,4) if cover else r/2+Q(9,4)
    big=2*D-c
    eta=beta/2-h
    K=T if cover else H+1+2*r
    tau=Q(3,4) if cover else Q(3)
    P=0 if cover else 3
    I=P+r/2-tau
    L=0 if cover else Q(3,2)
    E=3+3*(H-2)/2+cover+q
    C0=E+P
    C1=E+I
    A=1+G+T-F
    B1=1-R+2*G-F
    # In the sum, a D vertex is at distance at most two. An earlier
    # cut can claim only the ordinary credit in the other direction.
    run=H if cover else H-2
    old=Q(1,2) if cover else Q(3)
    require(run-3>=2*tau and run-2*cover>=2*tau+old)
    spare=run-(4 if cover else 6)
    require(spare>=0 and 2*r>=2*tau and min(run,2*r)+spare>=2*tau+old)
    single=max(P+j*(r/2-tau) for j in range(3))
    require(3+(H-2)/2+single<=U and H+1+cover+2*single<=K)
    require(H+1+P+2*max(0,r/2-tau)<=T)
    require(0<=eta and 2*eta<=G and r<=q and 3<=U<=T<=G<=R and K<=G)
    require(B>=max(Q0,beta/2) and Q0>=0 and d>=2*Q0+T-R)
    require(big>=c and big+c==2*D and 1+G-4*D==F)
    require(A>=max(B1,G) and A+T/2>=2*max(B1,G))
    require(1-R+2*G-2*B==F and 1-R+T-beta<=F)
    for f in range(2,5):
        require(1-f*R+max(G,T/2+2*beta,4*beta)+f*d<=F)
        require(1-f*R+max(G,T/2+2*beta,2*beta)+f*(d+2*eta)<=F)
    require(max(3+2*c,G+c,T+c+beta/2,G+Q0,U+B+c)<=R)
    require(G+B==R+beta/2 and T+B==R+eta)
    require(2*B+T-R<=min(G,3*R/5) and drop<=3*R/5)
    if cover:require(H==Q(9,2) and 2*s<=q and I==Q(3,16))
    else:require(11<=H<=Q(31,2) and 8*s>=6*s+3 and I==r/2)
    counts=masks(R,G,T,U,B,c,big,beta,Q0,drop,K)
    # Full opposite corner. A missing middle beside a full neighbor
    # costs at most I on its two letters if only that neighbor proposes.
    target=beta+drop
    accept=q-r/2
    require(max(I,P+r/2-tau)==I and L<=P and L+r/2-tau<=I)
    require(min(G,G-U+h,4*h,3*h+min(accept,q-I))>=target)
    require(min(2*(h+min(accept,q-I)),2*(h+q-I-r/2+tau))>=target)
    require(h+2*s+q-(r/2-tau+I)+L>=target and h+2*s+q-2*(r/2-tau)>=target)
    # Regular corners, and the two ends beside a nonspecial neighbor.
    require(max(K,T+c,3+2*c,C1-accept)<=R0-4*drop)
    require(max(G+c,C1,C0-accept)<=R0-2*drop and max(C0,C1)<=R)
    require(2*(R-G-Q0)>=drop)
    # Nonfull opposite corner. With three consecutive G the missing
    # flank precludes one type A. With a split, e and b may propose.
    require(max(K+beta-h,K+beta/2+eta,G+beta/2+eta-min(h,accept),G+beta-G+U)<=R)
    require(max(C0,C1)+beta-G+U<=R)
    N=max(2*eta,beta/2+eta-accept)
    require(C0+N-min(h,2*s)<=R and E+N<=R)
    twoA=C1+beta-accept
    oneA=C1+beta/2+eta
    require(max(oneA,twoA)-min(2*h,G-U,h+2*s)<=R)
    require(oneA-min(h+q-r,h+2*q-I-P,2*s+q-I)<=R)
    alpha=8*R+2*F
    def deduction(i):
        return alpha*comb(i,2)-i*(i-1)-2*i*(A+max(G,B1))+8*R*(i-3)
    if cover:
        require(alpha==Q(179,2) and 4*alpha+24*R==652)
        require(deduction(4)>=360 and deduction(5)>=750)
        require(alpha-2>=75 and 8*R>=2*(A+max(G,B1)))
        print('cover, deductions',deduction(4),deduction(5),dict(counts))
    else:
        require(alpha==19*H-21 and 4*alpha+24*R==142*H-198)
        allowance=max(min((82-18)*m,236-4-18*m) for m in range(1,237))
        slack=min(deduction(i)-i*(allowance+(472 if 2*(i-2)>18 else 0)) for i in range(4,54))
        require(allowance==178 and slack>=68)
        print('six directions, H and margin',H,slack,dict(counts))


if __name__=='__main__':
    account(Q(9,2),True)
    for h in (Q(11),Q(31,2)):account(h,False)

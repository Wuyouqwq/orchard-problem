"""Independent construction and reverse-oriented integer flows for ranked.md."""
from collections import Counter
from audit_282 import arc, cycles, require
from audit_range import cost


def blocks(a):
    # Subtract 1,4,7 to obtain strict ranks in [0,a-9].
    # Run through the *upper* half of the sums, including the middle.
    t=a-8
    for d in range(3*t-6,(3*(t-1)+1)//2-1,-1):
        rows=[]
        for z in range(t-1,1,-1):
            for y in range(min(z-1,d-z),max(0,(d-z)//2),-1):
                x=d-z-y
                if 0<=x<y:
                    rows.append((6,z,y,x))
        yield 'line',d,rows
    for n in range(a-6,a//2,-1):
        groups=[[],[]]
        for d in range(n-4,3,-1):
            for i in range(a-n-2,0,-1):
                groups[(d-i)%2].append((6,i-d,i+d,i))
        for h,rows in enumerate(groups):
            yield 'repeated grid',(n,h),rows
    t=(a-1)//2
    yield 'one run',t,[(6,j,i,i+j) for j in range(t-2,4,-1) for i in range(j-4,0,-1)]
    x=(a-1)//3
    while x>=6:
        y=(a-x-1)//2
        yield 'two runs',x,[(6,j,i,i+j) for j in range(y-2,0,-1) for i in range(x-2,0,-1)]
        x-=1


def main():
    seen=Counter()
    bonuses={141:5920,140:5830,139:5640,138:5550,137:5370,136:5270,
             135:5100,134:5000,133:4840,132:4730,131:4580,130:4470}
    early={140:6940,139:6700,138:6640,137:6410,136:6350,135:6120}
    def price(a):
        return -((3675-414*a)//50)
    for n in range(119,12,-1):
        for rows in arc(n):
            require(cost(rows,price(130)*100//3)==0 and
                    cost(rows,19000)<=500*4470 and cost(rows,16000)<=500*6120,'cycle',n)
            seen['single']+=1
    for size in range(92,11,-1):
        r=price(max(130,2*size))
        for j,u in cycles(size).items():
            require(15*u<=j*r and (size>47 or u<=47*j),'two',size,j)
            if size<=50:
                price2=38 if size<=38 else 44 if size<=44 else 50
                require(u<=price2*j,'second pair',size,j)
            for s,e in early.items():
                if size*2<=s:require(u<=e+32*j,'primary',size,j,s)
            for a,b in bonuses.items():
                if 2*size<=a:
                    require(u-38*j<=b,'two',size,j,a)
        seen['pairs']+=1
    print('full models',dict(seen),flush=True)
    for a in range(185,129,-1):
        top=0
        for name,kind,rows in blocks(a):
            seen[name]+=1
            require(cost(rows,price(a)*100//3)==0,'price',a,name,kind)
            if a in early:
                require(cost(rows,16000)<=500*early[a],'at 32',a,name,kind)
            if a in bonuses:
                amount=cost(rows,19000)
                top=max(top,amount)
                require(amount<=500*bonuses[a],'intercept',a,name,kind,amount)
        if a in bonuses:
            print('allowance',a,(top+499)//500,flush=True)
        elif a%5==0:
            print('down through',a,dict(seen),flush=True)
    print('reverse integer allocations',dict(seen))


if __name__=='__main__':
    main()

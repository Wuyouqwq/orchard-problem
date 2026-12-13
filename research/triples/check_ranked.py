"""Ranked classes, including the one-time allowance at 38.

No configurations are generated.  The inputs of the flows are triples
of integer labels.  See ranked.md for the embedding into these models.
"""
from collections import Counter
from check_six import L, S, cycles, require

FIRST, LAST = 130, 185
BONUS32 = dict(zip(range(135,141), (6120,6350,6410,6640,6700,6940)))
BONUS = dict(zip(range(130,142), (4470,4580,4730,4840,5000,5100,5270,5370,5550,5640,5830,5920)))


def rate15(a):
    return (414*a-3675+49)//50


def ranked(a, sigma):
    # Label a position by its rank and by its place in the ordered triple.
    for i in range(1,a-1):
        for j in range(i+4,min(a-1,(sigma-i-2)//2)):
            k=sigma-i-j
            if j+4<=k<=a-2:
                yield 6,i,j,k


def models(a):
    # Reflection exchanges the first and third sets of labels.
    for sigma in range(15,3*(a-1)//2+1):
        yield 'ranked',sigma,list(ranked(a,sigma))
    # An unused end of the longer complete grid may be padded.
    for length in range(6,(a+1)//2):
        for parity in (0,1):
            yield 'split',(length,parity),[(6,i,j,k) for _,i,j,k in
                                          L.split_orbit(a-length,length,parity)]
    t=(a-1)//2
    yield 'repeat',t,[(6,i,j,k) for _,i,j,k in L.one_run(t)]
    for x in range(6,(a-1)//3+1):
        y=(a-x-1)//2
        yield 'separate',(x,y),[(6,i,j,k) for _,i,j,k in L.two_runs(x,y)]


def main():
    counts=Counter()
    # A single complete orbit can have at most 119 places.
    maxcost=max32=0
    for b in range(13,120):
        for i in range(3):
            rows=[(6,x,y,z) for _,x,y,z in L.arc(b,i)]
            L.allocate(rows,S*rate15(FIRST)//15,0,('full',b,i))
            total=6*S*len(rows)
            maxcost=max(maxcost,total-L.allocate(rows,38*S,total,('full',b,i)))
            max32=max(max32,total-L.allocate(rows,32*S,total,('full32',b,i)))
            counts['full']+=1
    require(maxcost<=min(BONUS.values())*S,'full allowance',maxcost)
    require(max32<=min(BONUS32.values())*S,'full at 32',max32)
    # For the small two-cycle exception also retain the lower rate 47.
    C=Counter()
    later={}
    for n in range(12,LAST//2+1):
        c=cycles(n)
        for limit in (38,44,50):
            if n<=limit:require(all(v<=limit*j for j,v in c.items()),'subgroup',n,limit)
        if n<=47:
            require(all(v<=47*j for j,v in c.items()),'small pair',n)
        if 2*n<=FIRST:
            C|=c
        else:
            later[2*n]=c
        counts['pairs']+=1
    print('complete orbits',dict(counts),'single allowance',maxcost//S,flush=True)
    for a in range(FIRST,LAST+1):
        if a>FIRST and not a%2:
            C|=later[a]
        price=S*rate15(a)//15
        require(all(15*v<=rate15(a)*j for j,v in C.items()),'pairs',a)
        opts={'full':maxcost,'pairs':S*max(v-38*j for j,v in C.items())}
        extra=max(max32,S*max(v-32*j for j,v in C.items()))
        for name,code,rows in models(a):
            counts[name]+=1
            L.allocate(rows,price,0,(name,a,code))
            if a in BONUS:
                total=6*S*len(rows)
                cost=total-L.allocate(rows,38*S,total,(name,a,code))
                opts[name]=max(opts.get(name,0),cost)
            if a in BONUS32:
                total=6*S*len(rows)
                extra=max(extra,total-L.allocate(rows,32*S,total,(name,a,code)))
        if a in BONUS32:
            require(extra<=S*BONUS32[a],'extra',a,extra)
            print(a,'at 32',(extra+S-1)//S,flush=True)
        if a in BONUS:
            require(max(opts.values())<=S*BONUS[a],'allowance',a,opts)
            print(a,'allowances',{k:(v+S-1)//S for k,v in opts.items()},flush=True)
        elif a%5==0:
            print('through',a,dict(counts),flush=True)
    print('ranked and complete models',dict(counts))


if __name__=='__main__':
    main()

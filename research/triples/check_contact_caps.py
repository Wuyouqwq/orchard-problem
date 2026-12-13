"""Check only the new primary-class allocations for sizes 120..127."""
import csv
from collections import Counter, defaultdict
from pathlib import Path
from check_contact import (allocate, blocks, circle_rows, cycles, endpoint, models,
                           require, reverse_cycles, reverse_endpoint)


def read(name):
    with Path(__file__).with_name(name).open(newline="",encoding="ascii") as f:
        data=csv.reader(f)
        next(data)
        return [tuple(map(int,row)) for row in data]


def keys(m,t):
    # Positive sizes use rank tables and the indicated single-orbit bound.
    # A negative size denotes two complete orbits. Its second key selects
    # the old recognition (0) or the new whole contact (1).
    if t==0:return (m,109),(m+4,115)
    if t==1:return (max(116,m-8),45),(max(116,m-4),45)
    n=55 if t==2 else (m-1)//2 if t==3 else m//2
    return (-n,0),(-n,1)


def prices():
    d=defaultdict(dict)
    for a,s,p,I in read("contact_caps.csv"):
        require(p>=0 and I>=0 and p not in d[a,s],"cap",a,s,p,I)
        d[a,s][p]=I
    expected={key for m in range(120,128) for t in range(5-m%2)
              for key in keys(m,t)}
    require(set(d)==expected,"missing or unexpected size",expected^set(d))
    return dict(d)


def report(reverse):
    d=prices()
    # The residual non-pair bounds apply when a complete pair has order
    # 40..55 (at most 97 positions) or at least 56 (at most 71).
    d[101,61]={51:0}
    d[75,69]={38:0}
    pair,contact=(reverse_cycles,reverse_endpoint) if reverse else (cycles,endpoint)
    seen=Counter()
    for n in range(12,64):
        for tag,table in enumerate([pair(n),contact(n)]):
            if n<=39:require(all(v<=41*i for i,v in table.items()),"small",n,tag)
            for (a,s),lines in d.items():
                if n<=-a and tag==s:
                    for p,I in lines.items():
                        require(all(v<=i*p+I for i,v in table.items()),n,tag,p,I)
                        seen["grid prices"]+=1

    def check(rows,table,source,kind):
        for p,I in table.items():
            allocate(rows,p*100,I,reverse,(source,p))
            seen[kind]+=1

    def best(tables):
        mins={}
        for table in tables:
            for p,I in table.items():
                mins[p]=min(mins.get(p,I),I)
        return mins

    for a in range(13,116):
        caps=best(table for (k,s),table in d.items() if a<=s and k>0)
        for rows in circle_rows(a,reverse):
            check(rows,caps,a,"one orbit")
    print("reverse" if reverse else "forward","circles",dict(seen),flush=True)
    for a in sorted({k for k,s in d if k>0}):
        caps=best(table for (k,s),table in d.items() if k==a)
        for name,key,rows in (blocks if reverse else models)(a):
            check(rows,caps,(a,name,key),"incomplete")
        if a in (119,125,131):
            print("rank",a,dict(seen),flush=True)
    return seen


if __name__=="__main__":
    require(report(False)==report(True),"different allocation counts")
    print("PASS the intermediate class table")

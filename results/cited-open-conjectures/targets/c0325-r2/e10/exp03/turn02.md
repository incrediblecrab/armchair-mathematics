```python
from pathlib import Path
import sys
work = Path("/tmp/singleton_glue_4e2sqngg")
(work / "cores.py").write_text(r'''
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb

def bits(m):
    while m:
        v=m&-m
        yield v.bit_length()-1
        m-=v

@lru_cache(None)
def parts(m):
    # All partitions, with singleton classes implicit.
    if not m: return ((),)
    v=m&-m
    out=list(parts(m^v))
    s=m^v
    while s:
        out.extend((s|v,)+r for r in parts(m^v^s))
        s=(s-1)&(m^v)
    return tuple(out)

def pairmap(n):
    return {ij:1<<k for k,ij in enumerate(combinations(range(n),2))}

@lru_cache(None)
def pm(n,g):
    p=pairmap(n)
    return sum(p[e] for e in combinations(bits(g),2))

def options(n,m):
    return [(g,sum(pm(n,z) for z in g)) for g in parts(m)]

def red_profiles(a,b):
    # Blue labels are freely permutable: sort their nonempty witness bins.
    allp=(1<<comb(a,2))-1
    opts=options(a,(1<<a)-1)
    nonempty=sorted((g,x) for g,x in opts if g)
    def rec(used,lo,gs):
        left=b-len(gs)
        if (allp^used).bit_count()<left: return
        if not left:
            if used==allp: yield tuple(gs)
            return
        for i in range(lo,len(nonempty)):
            g,x=nonempty[i]
            if not used&x:
                yield from rec(used|x,i+1,gs+[g])
    for h,hx in opts:
        for blues in rec(hx,0,[]):
            yield h,blues

def complete(a,b,h,bs):
    full=(1<<b)-1
    allp=(1<<comb(b,2))-1
    admiss=[full^sum(1<<j for j,g in enumerate(bs) if any(z>>i&1 for z in g))
            for i in range(a)]
    opts=[[(g,x) for g,x in options(b,m) if g] for m in admiss]
    hinv={x:g for g,x in options(b,full)}
    order=sorted(range(a),key=lambda i:len(opts[i]))
    chosen=[None]*a
    def rec(k,used):
        if k==a:
            bh=hinv.get(allp^used)
            if bh is not None:
                H=1<<(a+b)
                yield tuple(sorted(
                    [z|H for z in h]+[(z<<a)|H for z in bh]+
                    [z|(1<<(a+j)) for j,g in enumerate(bs) for z in g]+
                    [(z<<a)|(1<<i) for i,g in enumerate(chosen) for z in g]))
            return
        i=order[k]
        for g,x in opts[i]:
            if not used&x:
                chosen[i]=g
                yield from rec(k+1,used|x)
    yield from rec(0,0)

def violates(n,L,S):
    N=S.bit_count()
    if N<3: return False
    defect=comb(N,2)-3
    for z in L:
        k=(z&S).bit_count()
        if k==N: return False
        if k>=3: defect-=comb(k,2)+k-3
    return defect<0

def first_violation(n,L):
    # All masks with fewer than seven elements satisfy Melchior unless
    # proved otherwise as well: test them, not just larger restrictions.
    E=(1<<n)-1
    for k in range(n,2,-1):
        for omit in combinations(range(n),n-k):
            S=E^sum(1<<i for i in omit)
            if violates(n,L,S): return S
    return 0
''')
sys.path.insert(0,str(work))
from cores import *
for a,b in [(4,4),(4,5),(4,6)]:
    n=a+b+1
    counts=Counter()
    examples={}
    for h,bs in red_profiles(a,b):
        counts["red profiles"]+=1
        for L in complete(a,b,h,bs):
            counts["completed"]+=1
            s=first_violation(n,L)
            key=("Melchior failure",s.bit_count()) if s else "survives"
            counts[key]+=1
            examples.setdefault(key,(L,s))
    print((a,b),dict(counts))
    for k in examples:
        print("example",k,examples[k])
```

```python
from pathlib import Path
import tempfile, time
work = Path(tempfile.mkdtemp(prefix="sevenholes-"))
print("WORK", work, flush=True)
src = r'''
from itertools import combinations
from collections import Counter, defaultdict
from math import gcd

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def canon(D,n):
    return min(tuple(sorted(((x-a)*u)%n for x in D))
               for a in D for u in range(1,n) if gcd(u,n)==1)

def shapes(n):
    # Four edges form three paths (singletons allowed), or one cycle and paths.
    out = set()
    for g in range(1,n):
        if n%g or n//g<=2: continue
        def put(L):
            if len(set(L))==7:
                out.add(tuple(sorted(L)))
        for p,q,r in [(5,1,1),(4,2,1),(3,3,1),(3,2,2)]:
            if max(p,q,r)>n//g: continue
            A = tuple((i*g)%n for i in range(p))
            for a in range(1,n):
                C = A+tuple((a+i*g)%n for i in range(q))
                if len(set(C))!=p+q: continue
                for b in range(a+1 if q==r else 1,n):
                    put(C+tuple((b+i*g)%n for i in range(r)))
        if n//g==4:
            A = tuple(range(0,n,g))
            for C in combinations((i for i in range(n) if i not in A),3):
                put(A+C)
        if n//g==3:
            A = tuple(range(0,n,g))
            for a in range(1,n):
                C=A+(a,(a+g)%n)
                if len(set(C))!=5: continue
                for uv in combinations((i for i in range(n) if i not in C),2):
                    put(C+uv)
    # Remove entire affine orbits without canonicalizing each copy.
    while out:
        D=min(out)
        for u in range(1,n):
            if gcd(u,n)==1:
                for a in D: out.discard(tuple(sorted(((x-a)*u)%n for x in D)))
        yield D

def local(n,D):
    # For each H subset of D, exact placements, intersecting point columns.
    allp=(1<<n)-1
    cols=[sum(1<<((x-y)%n) for y in D) for x in D]
    P=[allp]*128
    for h in range(1,128):
        b=h&-h
        P[h]=P[h^b]&cols[b.bit_length()-1]
    return P

def anchor_pools(n,D,stats):
    if any(set((x+t)%n for x in D)==set(D) for t in range(1,n)):
        stats['periodic']+=1
        return
    P=local(n,D)
    M=[p.bit_count() for p in P]
    allp=(1<<n)-1
    def rot(p,t):
        return ((p<<t)&allp)|(p>>(n-t))
    seen=set()
    for h in range(1,128):
        p=P[h]; k=M[h]
        if k<2: continue
        E=[j for j in range(128) if M[j]>=k]
        if min(k*len(E)-(k-1)*(1<<h.bit_count()), n*len(E)//k)<129:
            continue
        A=min(rot(p,n-t) for t in bits(p))
        if A in seen: continue
        seen.add(A)
        stats['anchors']+=1
        # A hole occurring in several anchor blocks is counted only in the first.
        w=Counter()
        prev=0
        for t in bits(A):
            for j in E:
                q=rot(P[j],t)
                if not q&prev: w[q]+=1
            prev|=1<<t
        if sum(w.values())<129: continue
        stats['before_degree']+=1
        while w:
            new={p:v for p,v in w.items() if sum(z for q,z in w.items() if p&q)>=129}
            if len(new)==len(w): break
            w=new
        if w:
            stats['after_degree']+=1
            yield A,w
'''
(work/'seven.py').write_text(src)
import sys
sys.path.insert(0,str(work))
from seven import *
tic=time.monotonic()
for n in range(7,19):
    stats=Counter()
    survivors=[]
    Ds=list(shapes(n))
    if n<=14:
        direct={canon((0,)+s,n) for s in combinations(range(1,n),6)
                if any(sum((x+t)%n in ((0,)+s) for x in ((0,)+s))>=4
                       for t in range(1,n) if 2*t%n)}
        assert direct=={canon(d,n) for d in Ds}
    for d in Ds:
        for A,w in anchor_pools(n,d,stats):
            survivors.append((sum(w.values()),len(w),d,A))
    print(n,len(Ds),dict(stats),"largest remaining pool",max(survivors,default=None),
          "elapsed",round(time.monotonic()-tic,2),flush=True)
```

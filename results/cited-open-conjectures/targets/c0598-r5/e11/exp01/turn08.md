```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import time

# Audit the only prerequisite needed from the earlier log: deleting a leaf
# cannot leave a dominating four-vertex star, allowing arbitrary leaf edges.
# No hypothesis about the complement or about the exterior is used here.
E = tuple(combinations(range(4),2))
def bits(x):
    while x:
        a=x&-x
        yield a.bit_length()-1
        x-=a
def add(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)
def star(b):
    return tuple(sum(1<<j for j in range(4) if j!=i and
                     b>>E.index(tuple(sorted((i,j))))&1) for i in range(4))
def path6(A):
    def go(path,available):
        if len(path)==6:return path
        i=path[-1]
        rest=available&~(A[i]|(1<<i))
        for v in bits(A[i]&available):
            p=go(path+(v,),rest)
            if p:return p
    for i in range(len(A)):
        p=go((i,),((1<<len(A))-1)^(1<<i))
        if p:return p

# New-vertex mask catalogue. The old graph is known P6-free; a new P6
# contains the new vertex and exactly five old vertices.
cat={}
for p in permutations(range(6)):
    k=sum(1<<t for t,(i,j) in enumerate(combinations(range(5),2)) if abs(p[i]-p[j])==1)
    m=sum(1<<i for i in range(5) if abs(p[i]-p[5])==1)
    cat.setdefault(k,set()).add(m)
@lru_cache(None)
def coord(n,j):
    h=1<<j
    return (((1<<(1<<n))-1)//((1<<h)+1))<<h
@lru_cache(maxsize=24000)
def cube(n,I,m):
    a=(1<<(1<<n))-1
    for i,j in enumerate(I):
        a &= coord(n,j) if m>>i&1 else ~coord(n,j)
    return a
@lru_cache(None)
def quints(n):
    return [(I,tuple(combinations(I,2))) for I in combinations(range(n),5)]
def allowed(A):
    n=len(A)
    out=sum(cube(n,(0,1,2,3),1<<j) for j in range(4))
    for I,es in quints(n):
        k=sum(((A[i]>>j)&1)<<t for t,(i,j) in enumerate(es))
        for m in cat.get(k,()):out &= ~cube(n,I,m)
    return out

# If three cops occupy Q except i, a winning robber is exterior and
# private to i. Moving the cops along a simple i--j path transfers the
# vacancy from i to j in one turn. Every named robber vertex is required
# to win at its own vacancy. It needs a winning neighbor in each of the
# other three private classes. Branch on every possible new such neighbor.
def check(A,counts,end):
    n=len(A)
    counts["nodes"]+=1
    counts["largest seed"]=max(counts["largest seed"],n)
    assert not path6(A)
    if n>=15 or time.monotonic()>end:
        counts["cutoff"]+=1
        return False
    ok=allowed(A)
    missing=[]
    for r in range(4,n):
        own=A[r]&15
        for j in range(4):
            q=1<<j
            if q==own or any(A[v]&15==q for v in bits(A[r]&~15)):continue
            opts=ok & coord(n,r) & cube(n,(0,1,2,3),q)
            missing.append((opts.bit_count(),r,j,opts))
    if not missing:
        counts["locally complete"]+=1
        return False
    k,r,j,opts=min(missing)
    if not k:
        counts["closed leaves"]+=1
        return True
    counts["internal"]+=1
    for m in bits(opts):
        if not check(add(A,m),counts,end):return False
    return True

for b,i in [(7,1),(15,0),(31,0),(63,0)]:
    A=star(b)
    # Verify legal simultaneous vacancy transfers by direct matching.
    for u in range(4):
        for v in range(4):
            C=[z for z in range(4) if z!=u]
            D=[z for z in range(4) if z!=v]
            assert any(all(x==y or A[x]>>y&1 for x,y in zip(C,p)) for p in permutations(D))
    ct=Counter();ret=[]
    for f in range(64):
        if any(not f>>E.index(tuple(sorted((i,j))))&1 for j in range(4) if i!=j):continue
        B=A
        for j in range(4):
            B=add(B,(1<<j)|sum(1<<(4+t) for t in range(j) if f>>E.index((t,j))&1))
        if path6(B):continue
        ret.append((f,check(B,ct,time.monotonic()+15)))
    print("Q-edge mask",b,"starting vacancy",i,"(private-edge mask, exhaustively closed)",ret,
          "counts",dict(ct),flush=True)
```

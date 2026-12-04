```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="biclique33-"))
src = r'''
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations as perm, product
from functools import lru_cache
from collections import Counter
import numpy as np

def bm(inds):
    return sum(1 << i for i in inds)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def pairs(n):
    return tuple(comb(range(n),2))

def from_edges(n,edges):
    g = [0]*n
    for i,j in edges:
        g[i] |= 1<<j
        g[j] |= 1<<i
    return tuple(g)

def add(g,m):
    return tuple(s | ((m>>i&1)<<len(g)) for i,s in enumerate(g))+(m,)

def Q(a,b):
    return from_edges(6,list(product(range(3),range(3,6)))+
        [(i+h,j+h) for h,k in ((0,a),(3,b)) for t,(i,j) in enumerate(pairs(3)) if k>>t&1])

def seed(a,b,w):
    g=Q(a,b)
    for i in range(6):
        g=add(g,(1<<i)|bm(6+j for t,(j,k) in enumerate(pairs(6)) if k==i and w>>t&1))
    return g

@lru_cache(None)
def path_masks(n):
    ix = {e:i for i,e in enumerate(pairs(n))}
    return frozenset(bm(ix[tuple(sorted(e))] for e in zip(p,p[1:]))
                     for p in perm(range(n)) if p[0]<p[-1])

@lru_cache(None)
def patterns(n):
    # For each possible labeled (n-1)-graph, list exact new neighborhoods
    # that complete it to the whole n-vertex path.
    tab={}
    e=pairs(n)
    for m in path_masks(n):
        low=bm(i for i,edge in enumerate(pairs(n-1)) if m>>e.index(edge)&1)
        high=bm(i for i in range(n-1) if m>>e.index((i,n-1))&1)
        tab.setdefault(low,set()).add(high)
    return tab

def small(g,S):
    return bm(i for i,(u,v) in enumerate(comb(S,2)) if g[u]>>v&1)

def p6(g):
    return next((S for S in comb(range(len(g)),6) if small(g,S) in path_masks(6)),None)

@lru_cache(None)
def spread(S,h):
    return bm(v for i,v in enumerate(S) if h>>i&1)

@lru_cache(None)
def assignment_bit(n,i):
    block=1<<i
    return (((1<<(1<<n))-1)//((1<<block)+1))<<block

@lru_cache(maxsize=16384)
def cube(n,S,h):
    w=(1<<(1<<n))-1
    for i,s in enumerate(S):
        f=assignment_bit(n,s)
        w &= f if h>>i&1 else ~f
    return w

def extensions(g):
    # Bit m is set iff contact assignment m is dominated by Q and P6-compatible.
    n=len(g)
    ok=((1<<(1<<n))-1) & ~cube(n,tuple(range(6)),0)
    tab=patterns(6)
    for S in comb(range(n),5):
        for h in tab.get(small(g,S),()):
            ok &= ~cube(n,S,h)
    return ok

def free_seeds(a,b):
    base=seed(a,b,0)
    e=pairs(6)
    ix={edge:i for i,edge in enumerate(e)}
    prohib=set()
    for S in comb(range(12),6):
        free=tuple((idx,ix[(u-6,v-6)]) for idx,(u,v) in enumerate(comb(S,2)) if u>=6)
        fm=bm(i for i,j in free)
        fixed=small(base,S)
        for p in path_masks(6):
            if p&~fm == fixed:
                use=tuple(j for i,j in free)
                val=bm(k for k,(i,j) in enumerate(free) if p>>i&1)
                prohib.add((use,val))
    ok=(1<<(1<<15))-1
    for S,v in prohib:
        ok &= ~cube(15,S,v)
    return ok

def autom(a,b):
    q=Q(a,b)
    pp=(x+tuple(i+3 for i in y) for x,y in product(perm(range(3)),repeat=2))
    ans=[]
    for p0 in pp:
        for p in (p0,tuple((i+3)%6 for i in p0)):
            if all((q[i]>>j&1)==(q[p[i]]>>p[j]&1) for i,j in pairs(6)):
                ans.append(p)
    return ans

def orbits(a,b,ok):
    e=pairs(6)
    im=[[1<<e.index(tuple(sorted((p[i],p[j])))) for i,j in e] for p in autom(a,b)]
    reps=[]
    while ok:
        z=ok&-ok
        m=z.bit_length()-1
        orb={sum(t[i] for i in bits(m)) for t in im}
        assert all(ok>>k&1 for k in orb)
        for k in orb:
            ok ^= 1<<k
        reps.append((m,len(orb)))
    return reps
'''
(work/'exp.py').write_text(src)
exec(src)
stats={}
seeds=[]
for a,b in cwr((0,1,3,7),2):
    ok=free_seeds(a,b)
    reps=orbits(a,b,ok)
    H=Counter()
    for w,sz in reps:
        seeds.append((a,b,w,sz))
        H[w.bit_count()]+=1
    assert sum(sz for _,sz in reps)==ok.bit_count()
    for w,sz in reps[::max(1,len(reps)//5)]:
        assert not p6(seed(a,b,w))
    print((a,b),"labeled private seeds",ok.bit_count(),"orbits",len(reps),
          "orbits by witness-edge count",dict(sorted(H.items())),flush=True)
import json
(work/'seeds.json').write_text(json.dumps(seeds))
print("WORK",str(work),"TOTAL",len(seeds))
```


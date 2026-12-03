```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="g14-cuts-"))
src = r'''
from itertools import combinations, product
from collections import Counter
from array import array
from functools import lru_cache
import numpy as np

F = [tuple(sorted(t)) for t in [
 (0,1,2),(0,1,7),(0,6,7),(0,5,6),(0,4,5),(0,3,4),(0,2,3),
 (2,3,11),(3,4,11),(4,5,12),(5,6,12),
 (1,7,9),(7,9,13),(8,9,13),(1,8,9),(1,2,8),
 (2,8,10),(2,10,11),(4,11,12),(10,11,12),(6,10,12),
 (6,10,13),(6,7,13),(8,10,13)]]
K = (3,5,9)
A = sum(1 << i for i,t in enumerate(F) if set(t).isdisjoint(K))
E = sorted({e for t in F for e in combinations(t,2)})
N = [sum(1 << (u^v^x) for u,v in E if x in (u,v)) for x in range(14)]
I = [sum(1 << i for i,t in enumerate(F) if set(e)<=set(t)) for e in E]
assert len(E)==36 and len(set(F))==24 and all(s.bit_count()==2 for s in I)
assert [v for v,s in enumerate(N) if s.bit_count()==4]==list(K)
assert A.bit_count()==12
def bits(b):
    while b:
        x = b & -b
        yield x.bit_length()-1
        b ^= x

def trees(visit, limit=12):
    # The smallest face is the root. At each frontier, skip or take its
    # next edge; a skipped edge cannot re-enter the tree from its far end.
    fan = [sum(1<<j for j,s in enumerate(I) if s>>i&1) for i in range(len(F))]
    losses = [sum(1<<i for i,x in enumerate(K) if x in e) for e in E]
    nb = N[:]
    for root in range(len(F)):
        allowed = sum(1<<j for j,s in enumerate(I) if (s & -s) >= 1<<root)
        out = [s & allowed for s in fan]
        def dfs(faces,cut,front,dem,k):
            if k>=2:
                visit(faces,cut,nb,dem,k)
            if k==limit:
                return
            while front:
                b = front & -front
                front ^= b
                j = b.bit_length()-1
                new = I[j] & ~faces
                if not new or dem & losses[j]:
                    continue
                u,v = E[j]
                nb[u] ^= 1<<v
                nb[v] ^= 1<<u
                dfs(faces|new, cut|b, front|out[new.bit_length()-1],
                    dem|losses[j], k+1)
                nb[u] ^= 1<<v
                nb[v] ^= 1<<u
        dfs(1<<root,0,out[root],0,0)

def global_maps():
    # Ignore all properness except that implied by the twelve rainbow faces.
    req = [set() for _ in N]
    for i in bits(A):
        for u,v in combinations(F[i],2):
            req[u].add(v)
            req[v].add(u)
    c = [-1]*14
    c[:3] = [0,1,2]  # 012 is rainbow in this sufficient-condition screen
    order = [v for v in range(3,14) if v not in K]
    ans = []
    def rec(j):
        if j==len(order):
            if all(len({c[u] for u in bits(N[v])})>=3 for v in K):
                for cols in product(range(4),repeat=3):
                    for v,x in zip(K,cols):
                        c[v]=x
                    ans.append(c[:])
            return
        v=order[j]
        blocked={c[u] for u in req[v]}
        for x in range(4):
            if x not in blocked:
                c[v]=x
                rec(j+1)
        c[v]=-1
    rec(0)
    return np.asarray(ans,dtype=np.uint8).reshape(-1,14)

def screener(maps):
    cols = (np.uint8(1) << maps.T).copy()
    pop = np.array([s.bit_count() for s in range(16)],dtype=np.uint8)
    full = (1<<len(maps))-1
    @lru_cache(None)
    def accept(s):
        if s.bit_count()<=1:
            return full
        mask=np.bitwise_or.reduce(cols[list(bits(s))],axis=0)
        good=pop[mask]>=min(3,s.bit_count())
        return int.from_bytes(np.packbits(good,bitorder="little").tobytes(),"little")
    def find(nb):
        w=full
        for v in (3,5,9,1,4,7,8,11,12,13,0,2,6,10):
            w &= accept(nb[v])
            if not w:
                break
        return w
    return find
'''
(work/"g14.py").write_text(src)
exec(src)
maps = global_maps()
find = screener(maps)
stats = Counter()
miss = array("Q")
witness = None
def visit(faces,cut,nb,dem,k):
    global witness
    w = find(nb)
    h = (A & ~faces).bit_count()
    stats[k,dem.bit_count(),bool(w),"cuts"] += 1
    stats[k,dem.bit_count(),bool(w),"masks"] += 1<<h
    if not w:
        miss.append(cut)
    elif dem==7 and witness is None:
        c = maps[(w & -w).bit_length()-1].tolist()
        seen = [len({c[u] for u in bits(s)}) for s in nb]
        assert all(t>=min(3,s.bit_count()) for t,s in zip(seen,nb))
        witness = ([E[j] for j in bits(cut)], c, seen, h)
trees(visit)
with (work/"miss.bin").open("wb") as f:
    miss.tofile(f)
print("work",work,"global normalized maps",len(maps))
print("k : cuts, cuts without global witness, guard masks, masks on unresolved cuts")
for k in range(2,13):
    def n(w,what):
        return sum(stats[k,d,w,what] for d in range(4))
    print(k,n(0,"cuts")+n(1,"cuts"),n(0,"cuts"),
          n(0,"masks")+n(1,"masks"),n(0,"masks"))
print("by number of demoted stars: (cuts, unresolved)")
for d in range(4):
    a,b=(sum(stats[k,d,w,"cuts"] for k in range(2,13)) for w in (0,1))
    print(d,a+b,a)
print("three-demotion witness: deleted edges, colors, seen counts, #optional faces",witness)
print("first unresolved cuts",[[E[j] for j in bits(q)] for q in miss[:3]])
```

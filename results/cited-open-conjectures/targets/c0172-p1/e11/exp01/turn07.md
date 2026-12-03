```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from math import perm
import numpy as np

m=6
patch=((0,1,12),(0,6,11),(0,6,12),(1,2,12),(2,3,13),(2,6,7),
       (2,6,12),(2,7,13),(3,4,14),(3,7,13),(3,7,14),(4,5,14),
       (5,6,8),(5,6,9),(5,7,8),(5,7,14),(5,9,10),(6,7,8))
control=((2,3,4),(2,4,5),(1,2,5),(0,1,5))
U=tuple(range(6,15))
def tr(*v): return tuple(sorted(v))
def graph(F):
    N=defaultdict(set)
    for f in F:
        for a,b in combinations(f,2):
            N[a].add(b); N[b].add(a)
    return N
def disk(F,O):
    assert len(set(F))==len(F) and all(len(set(f))==3 for f in F)
    D=Counter(e for f in F for e in combinations(sorted(f),2))
    bd={tr(O[i-1],O[i]) for i in range(len(O))}
    assert {e for e in D if D[e]==1}==bd and all(x in (1,2) for x in D.values())
    N=graph(F)
    assert len(N)-len(D)+len(F)==1
    for v in N:
        link=defaultdict(set)
        for f in F:
            if v in f:
                a,b=set(f)-{v}; link[a].add(b); link[b].add(a)
        seen=set(); queue=[next(iter(link))]
        while queue:
            a=queue.pop()
            if a not in seen: seen.add(a); queue.extend(link[a]-seen)
        assert seen==set(link) and all(len(t) in (1,2) for t in link.values())
        assert sum(len(t)==1 for t in link.values())==(2 if v in O else 0)
    return len(N),len(D),len(F)
disk(patch,(0,1,2,3,4,5,10,9,6,11))
N=graph(patch)
d={u:min(3,len(N[u]))-min(3,len(N[u]-set(U))) for u in U}
minimal=[]
for k in range(1,len(U)+1):
    for t in combinations([u for u in U if d[u]],k):
        if any(set(z)<=set(t) for z in minimal): continue
        if sum(d[u] for u in t)>len(set.union(*(N[u]&set(U) for u in t))):
            minimal.append(t)
print("reservation demands",d,"minimal deficient sets",minimal)

# One bit for EVERY unrestricted assignment on U. No properness on the patch.
nmap=4**len(U); ALL=(1<<nmap)-1
ix=np.arange(nmap,dtype=np.int32)
col={u:[int.from_bytes(np.packbits((ix//4**i%4)==c,bitorder="little").tobytes(),"little")
        for c in range(4)] for i,u in enumerate(U)}
@lru_cache(None)
def passes(internal,threshold,fixedmask):
    if fixedmask.bit_count()>=threshold: return ALL
    seen=[ALL if fixedmask>>c&1 else 0 for c in range(4)]
    for v in internal:
        for c in range(4): seen[c]|=col[v][c]
    ok=0
    for t in combinations(range(4),threshold):
        z=ALL
        for c in t: z &=seen[c]
        ok|=z
    return ok
def star(N,v,w):
    internal=tuple(sorted(N[v]&set(U)))
    colors={w[x] for x in N[v] if x not in U}
    return passes(internal,min(3,len(N[v])),sum(1<<c for c in colors))
def words(k):
    if not k: return [()]
    return [w+(c,) for w in words(k-1) for c in range(min(3,max(w,default=-1)+1)+1)]
def text(w): return ''.join(map(str,w))
allws=words(m)
ws=[w for w in allws if all(w[i-1]!=w[i] for i in range(m))]
def urows(w):
    f=dict(enumerate(w)); ok=ALL
    for v in U:
        if v not in (12,14): ok &=star(N,v,f)
    a=star(N,12,f); b=star(N,14,f)
    return [(ok&(a if j&1 else ~a)&(b if j&2 else ~b)).bit_count() for j in range(4)]
rows={w:urows(w) for w in allws}
A=sum(1<<j for j,w in enumerate(ws) if rows[w][3])
def show(B): return [text(w) for j,w in enumerate(ws) if B>>j&1]
print("unrestricted-rim support",sum(bool(v[3]) for v in rows.values()),"/",len(rows))
print("proper-rim rejections and exact counts by pass mask (12,14)",[(text(w),rows[w]) for w in ws if not rows[w][3]])

# Generate caps up to an interior relabeling using vertex splits. The inverse
# contracts an interior edge with no third common neighbor. Such an edge
# exists at a vertex strictly inside an innermost separating triangle, or at
# any interior vertex when no separating triangle exists.
@lru_cache(None)
def polys(a,b):
    if b-a<2: return ((),)
    return tuple(L+R+((a,k,b),) for k in range(a+1,b) for L in polys(a,k) for R in polys(k,b))
def split(F,n):
    for v in range(n):
        link=defaultdict(list)
        for f in F:
            if v in f:
                a,b=set(f)-{v}; link[a].append(b); link[b].append(a)
        ends=[a for a in link if len(link[a])==1]
        assert len(ends)==(2 if v<m else 0)
        first=min(ends or link); path=[first]; prev=None
        while True:
            nxt=[b for b in link[path[-1]] if b!=prev and b!=first]
            if not nxt: break
            prev=path[-1]; path.append(min(nxt))
        assert set(path)==set(link)
        cyc=not ends
        for i in range(len(path) if cyc else len(path)-1):
            for q in range(1,len(path) if cyc else len(path)-i):
                P=[path[(i+j)%len(path)] for j in range(q+1)]
                old={tr(v,a,b) for a,b in zip(P,P[1:])}
                new={tr(n,a,b) for a,b in zip(P,P[1:])}|{tr(v,n,P[0]),tr(v,n,P[-1])}
                yield frozenset((F-old)|new)
@lru_cache(None)
def relabels(p):
    return [tuple(range(m))+t for t in permutations(range(m,m+p))]
def canonical(F,p):
    return min(tuple(sorted(tr(k[a],k[b],k[c]) for a,b,c in F)) for k in relabels(p))
def cap_masks(p):
    n=len(ws); M=n*4**p
    E={}
    for i,j in combinations(range(m+p),2):
        bits=bytearray((M+7)//8)
        for h,x in enumerate(product(range(4),repeat=p)):
            for k,w in enumerate(ws):
                z=w+x
                if z[i]!=z[j]:
                    s=h*n+k; bits[s>>3]|=1<<(s%8)
        E[i,j]=int.from_bytes(bits,"little")
    def calc(F):
        z=(1<<M)-1
        for e in {e for f in F for e in combinations(f,2)}: z &=E[e]
        for k in range(2*p): z |= z>>(n*(1<<k))
        return z&((1<<n)-1)
    return calc
caps={tuple(sorted(f)) for f in polys(0,m-1)}
best=None; simulator=None
for p in range(4):
    calc=cap_masks(p); H=Counter(); supports=set(); sim=0
    for G in sorted(caps):
        B=calc(G); assert B
        supports.add(B); k=(A&B).bit_count(); H[k]+=1
        if B&~A==0:
            sim+=1
            if simulator is None: simulator=(p,G,show(B))
        key=(k,-(B&~A).bit_count(),p,G)
        if best is None or key<best[0]: best=key,show(A&B),show(B&~A)
    print("cap internal",p,"geometries",len(caps),"distinct supports",len(supports),
          "overlap histogram",sorted(H.items()),"caps simulating U",sim,flush=True)
    if p<3:
        caps={canonical(g,p+1) for f in caps for g in split(frozenset(f),m+p)}
print("sharpest tested exterior",best)
print("first proper planar simulator (any guarded exterior opposite this patch is compatible)",simulator)

# Count the maps of the expanded control graph directly by open neighborhoods.
# Keep the interface unrestricted, and sum over all four independent guard colors.
G=list(patch); guards=[]
for v,f in enumerate(control,15):
    guards.append(v); G.extend(tr(v,a,b) for a,b in combinations(f,2))
print("expanded (vertices,edges,bounded triangles)",disk(G,(0,5,10,9,6,11)))
NG=graph(G); total=0; byword={}; witness=None
for w in allws:
    f=dict(enumerate(w)); z=ALL
    for v in U+tuple(guards): z &=star(NG,v,f)
    if not z: continue
    count=0
    for a in product(range(4),repeat=len(guards)):
        f.update(zip(guards,a)); t=z
        for v in range(m): t &=star(NG,v,f)
        count+=t.bit_count()
        if t and witness is None:
            idx=(t&-t).bit_length()-1
            g=f|{u:(idx//4**i)%4 for i,u in enumerate(U)}
            assert all(len({g[x] for x in NG[v]})>=min(3,len(NG[v])) for v in NG)
            witness=text([g[v] for v in range(len(g))])
    if count:
        byword[text(w)]=count
        total+=count*perm(4,len(set(w)))
print("expanded lifts per fixed normalized word",byword,"total unrestricted valid maps",total,
      "witness in vertex order 0..18",witness)
```

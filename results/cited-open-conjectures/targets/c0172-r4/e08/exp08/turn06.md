```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[v] = "1"
import itertools
from functools import lru_cache
import numpy as np
import networkx as nx
from sympy import prevprime

# Full nonproper counts for the larger, asymmetric two-edge-spoke deletion.
# Fix the five spoke colors; enumerate private assignments in a bitset batch.
L = nx.from_graph6_bytes(b"QhfBKWFAWD`B?bA@b?GCFK_Nw??")
ok, emb = nx.check_planarity(L)
assert ok
rim = list(emb.neighbors_cw_order(4))
L.remove_node(4)
I = nx.Graph()
for i in range(5):
    for f in [(i,(i+1)%5,5+i),(i,5+i,5+(i-1)%5),(10,5+i,5+(i+1)%5)]:
        I.add_edges_from(itertools.combinations(f,2))

pc = np.array([m.bit_count() for m in range(16)],np.uint8)
cap = np.where(pc>=3,15,np.arange(16)).astype(np.uint8)
perms = [(0,*p) for p in itertools.permutations((1,2,3))]
rename = {p:[sum(1<<p[c] for c in range(4) if m>>c&1) for m in range(16)] for p in perms}
states = [(x,y,a,b) for x,y in itertools.product(range(4),repeat=2)
          for a,b in itertools.product(range(1,16),repeat=2)
          if cap[a]==a and cap[b]==b and a&1 and a&(1<<y) and b&(1<<x)]
idx = {s:j for j,s in enumerate(states)}
d = len(states)
K = np.array([[x==u and y==v and (a|s).bit_count()>=3 and (b|t).bit_count()>=3
               for u,v,s,t in states] for x,y,a,b in states],dtype=np.float64)
terms = [(15,1),(3,-3),(6,-3),(1,2),(2,6)]

def profile(g,boundary):
    h,a,b,r,t = boundary
    priv = sorted(set(g)-set(boundary))
    assert min(dict(g.degree()).values())>=3
    inner,outer = priv[:8],priv[8:]
    def varying(side):
        z = np.arange(4**len(side),dtype=np.int32)
        bits = {v:np.uint8(1)<<((z>>(2*j))&3).astype(np.uint8) for j,v in enumerate(side)}
        return {v:np.bitwise_or.reduce([bits[w] for w in set(g[v])&set(side)],axis=0)
                if set(g[v])&set(side) else np.zeros(len(z),np.uint8) for v in g}
    A,B = varying(inner),varying(outer)
    ni,no = 4**len(inner),4**len(outer)
    def packed(booleans):
        return int.from_bytes(np.packbits(booleans,bitorder="little").tobytes(),"little")
    passes = {v:[packed(pc[A[v]|m]>=min(3,g.degree(v))) for m in range(16)] for v in priv}
    D = np.zeros((16,d,d),np.int64)
    visited = set()
    for colors in itertools.product(range(4),repeat=4):
        if colors in visited: continue
        images = {tuple(p[c] for c in colors):p for p in perms}
        visited.update(images)
        c = dict(zip(boundary,(0,*colors)))
        fixed = {v:sum(1<<q for q in {c[w] for w in g[v] if w in c}) for v in g}
        O = {v:B[v]|fixed[v] for v in g}
        opts = [[m for m in range(1,16) if cap[m]==m and (m&fixed[v])==fixed[v]]
                for v in boundary]
        rad = 1
        tables = []
        for v,ms in zip(boundary,opts):
            lookup = np.array([ms.index(int(cap[m|fixed[v]]))*rad for m in range(16)],np.uint16)
            tables.append({m:lookup[A[v]|m] for m in set(O[v].tolist())})
            rad *= len(ms)
        assert rad<=65536
        counts = np.zeros(rad,np.int64)
        for j in range(no):
            passed = (1<<ni)-1
            for v in priv:
                passed &= passes[v][O[v][j]]
                if not passed: break
            if not passed: continue
            flags = np.frombuffer(passed.to_bytes((ni+7)//8,"little"),dtype=np.uint8)
            where = np.flatnonzero(np.unpackbits(flags,bitorder="little")[:ni])
            keys = tables[0][O[h][j]][where]
            for v,tab in zip(boundary[1:],tables[1:]):
                keys += tab[O[v][j]][where]
            counts += np.bincount(keys,minlength=rad)
        for key in np.flatnonzero(counts).tolist():
            n = counts[key]
            masks = []
            for ms in opts:
                key,j = divmod(key,len(ms))
                masks.append(ms[j])
            for (x,y,z,w),p in images.items():
                hm,am,bm,rm,tm = (rename[p][m] for m in masks)
                D[hm,idx[x,y,am,bm],idx[z,w,rm,tm]] += n
    assert len(visited)==256
    good = [i for i,(_,_,a,b) in enumerate(states) if a==15 and b==15]
    alone = int(D[15][np.ix_(good,good)].sum())
    mats = []
    for allowed,_ in terms:
        C = D[[m for m in range(16) if not m&~allowed]].sum(axis=0).astype(np.float64)
        mats.append((K@C,K@C.T))
    print("boundary,private-pass pinned,standalone pinned,occupied joint records:",
          boundary,int(D.sum()),alone,np.count_nonzero(D),flush=True)
    return mats,alone

TI,nI = profile(I,(0,1,2,4,3))
TL,nL = profile(L,(rim[0],rim[-1],rim[-2],rim[1],rim[2]))
assert (nI,nL)==(55530,52232304) and all(np.array_equal(a,b) for a,b in TI)

# Symbols 0,1 are forward/reflected L; 2 is the unmarked icosahedral disk.
def necklaces(k):
    return sorted({min(w[i:]+w[:i] for i in range(k))
                   for w in itertools.product(range(2),repeat=k)})
words = [w for k in (5,7) for w in necklaces(k)]
words += [(2,)*5,(2,)*7,(2,0,2,1,0),(2,0,2,1,2,0,1)]
bounds = [4**sum(8 if s==2 else 14 for s in w) for w in words]
res,mod,p = [0]*len(words),1,1<<21
while mod<=max(bounds):
    p = int(prevprime(p))
    assert d*(p-1)**2<2**53
    ans = [0]*len(words)
    for j,(_,coef) in enumerate(terms):
        mats = [TL[j][0]%p,TL[j][1]%p,TI[j][0]%p]
        @lru_cache(None)
        def prod(w):
            if len(w)==1: return mats[w[0]]
            cut = len(w)//2
            return (prod(w[:cut])@prod(w[cut:]))%p
        for i,w in enumerate(words):
            cut = len(w)//2
            X,Y = prod(w[:cut]),prod(w[cut:])
            tr = int(((X*Y.T).sum(axis=0)%p).sum())%p
            ans[i] += coef*tr
        prod.cache_clear()
    inv = pow(mod,-1,p)
    res = [a+mod*((b-a)*inv%p) for a,b in zip(res,ans)]
    mod *= p
assert all(0<=a<=b for a,b in zip(res,bounds))
res = [4*a for a in res]
assert res[-4:-2]==[16135039926336762780984,7082024148022243241200032277704]
for k in (5,7):
    rows = [(n,''.join(map(str,w))) for n,w in zip(res,words) if len(w)==k and 2 not in w]
    print("L k, graph order, reps, distinct counts, zeros, min, max:",
          k,1+14*k,len(rows),len({n for n,_ in rows}),sum(n==0 for n,_ in rows),
          min(rows),max(rows),flush=True)
print("mixed L/I exact labeled counts:",list(zip(words[-2:],res[-2:])))
```

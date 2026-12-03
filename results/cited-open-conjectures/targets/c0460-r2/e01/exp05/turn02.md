```python
from itertools import combinations, product
from functools import lru_cache
from math import isqrt, lcm
from collections import Counter
import sympy as sp
import networkx as nx

E = list(combinations(range(4), 2))
I = [[e for e,p in enumerate(E) if v in p] for v in range(4)]
P = [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]
def split(k):
    t = max(i for i in range(1,isqrt(k)+1) if k % (i*i) == 0)
    return t,k//(t*t)
C = lcm(*range(1,8))**2
basis = sorted({split(d*f)[1] for d in range(1,8) for f in range(1,8)})
Z = (0,)*len(basis)
def add(*xs):
    return tuple(map(sum,zip(*xs))) if xs else Z
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
@lru_cache(None)
def sign(x):
    if not any(x): return 0
    q = 10**8
    while True:
        t = [isqrt(r*q*q) for r in basis]
        a = sum(u*v for u,v in zip(x,t))
        lo = a + sum(min(0,u) for u,r in zip(x,basis) if r != 1)
        hi = a + sum(max(0,u) for u,r in zip(x,basis) if r != 1)
        if lo > 0: return 1
        if hi < 0: return -1
        q *= q
def expr(x):
    return sum(a*sp.sqrt(r) for a,r in zip(x,basis))/C
@lru_cache(None)
def defect(d,f):
    x = list(Z)
    x[0] = C//d+C//f
    t,r = split(d*f)
    x[basis.index(r)] -= 2*t*(C//(d*f))
    return tuple(x)

@lru_cache(None)
def local(p,m):
    blocks = range(max(p)+1)
    ends = [sorted({p[k] for k in range(3) if k != j}) for j in range(3)]
    d = [len(blocks)-1 + sum(n for n,bs in zip(m,ends) if b in bs) for b in blocks]
    return (add(*(defect(d[a],d[b]) for a,b in combinations(blocks,2))),
            max(d), tuple(tuple(sorted(d[b] for b in bs)) for bs in ends))
@lru_cache(None)
def segment(left,right,m):
    a,b = len(left),len(right)
    def att(ds,k):
        return add(*(defect(d,k) for d in ds))
    at = add(att(left,a+1),att(right,b+1))
    vals = [add(att(left,a+b),att(right,a+b)),add(at,defect(a+1,b+1)),
            add(at,defect(a+1,2),defect(2,b+1))]
    j = 2
    for i in (0,1):
        if sign(sub(vals[i],vals[j])) > 0: j=i
    return tuple(m*u for u in vals[j]),(0,1,5)[j]

best = {}
above = Counter()
for m in product((1,2),repeat=6):
    loc = [[local(p,tuple(m[e] for e in I[v])) for p in P] for v in range(4)]
    for p in product(range(5),repeat=4):
        if p == (4,)*4: continue
        js = [loc[v][p[v]] for v in range(4)]
        seg = [segment(js[u][2][I[u].index(e)],js[v][2][I[v].index(e)],m[e])
               for e,(u,v) in enumerate(E)]
        s = add(*(j[0] for j in js),*(z[0] for z in seg))
        delta = max(j[1] for j in js)
        cls = "collapsed" if p == (0,)*4 else "partial"
        above[cls] += sign(sub(s,(2*C,)+Z[1:])) > 0
        for label,x in (("S",s),("S-Dport",sub(s,(delta*C,)+Z[1:]))):
            k = cls,label
            if k not in best or sign(sub(x,best[k][0])) > 0:
                best[k] = x,(p,m,tuple(z[1] for z in seg))

def direct(w):
    ps,m,L = w
    ports = [[("p",v,b) for b in P[p]] for v,p in enumerate(ps)]
    segs = [(a,b,1) for row in ports for a,b in combinations(sorted(set(row)),2)]
    for e,(u,v) in enumerate(E):
        for k in range(m[e]):
            a,b = ("c",e,k,0),("c",e,k,int(L[e]>0))
            if L[e]: segs.append((a,b,L[e]))
            for vtx,end in ((u,a),(v,b)):
                j = I[vtx].index(e)
                bs = {ports[vtx][i] for i in range(3) if i != j}
                segs.extend((port,end,1) for port in bs)
    H,X = nx.Graph(),nx.Graph()
    for i,(a,b,l) in enumerate(segs):
        H.add_edge(a,b,weight=l)
        nx.add_path(X,[a]+[("i",i,t) for t in range(1,l)]+[b])
    D = dict(nx.all_pairs_dijkstra_path_length(H))
    ecc = {c:max((h[a]+h[b]+l)//2 for a,b,l in segs) for c,h in D.items()}
    for i,(u,v,l) in enumerate(segs):
        for t in range(1,l):
            h = {a:min(t+D[u][a],l-t+D[v][a]) for a in H}
            # Split the center's own segment at offset t, including both halves.
            ecc["i",i,t] = max((h[u]+t)//2,(h[v]+l-t)//2,
                                max((h[a]+h[b]+n)//2 for j,(a,b,n) in enumerate(segs) if i!=j))
    assert ecc == nx.eccentricity(X)
    hist = Counter(tuple(sorted((X.degree[a],X.degree[b]))) for a,b in X.edges)
    R = sum(n/sp.sqrt(a*b) for (a,b),n in hist.items())
    return len(X),sorted(hist.items()),R,min(ecc.values())

print("Exact counts with max S > 2:",dict(above))
for k,(x,w) in sorted(best.items()):
    print(k,"exact maximum",expr(x),"partition indices, multiplicities, lengths",w)
    if k[1]=="S":
        n,h,R,rad = direct(w)
        assert sp.simplify(n-2*R-expr(x)) == 0
        print("  n, edge-degree histogram, R, split-segment radius:",n,h,R,rad)
```

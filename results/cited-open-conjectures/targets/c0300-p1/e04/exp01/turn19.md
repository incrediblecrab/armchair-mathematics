```python
from collections import Counter
from fractions import Fraction as F
from functools import reduce
from itertools import combinations, product
from math import gcd, lcm
from time import monotonic

import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = monotonic()
deadline = start + 245

# Consecutive C5 holdout, with middle terminal facing a. Remove a and C5.
# The four exterior vertices in disk order are x,y,b,c. Put K=not(X or Y).
# The exact extension criterion is L >= (3,1,1,2), in eighths, where
# L=(|K|, |K\B|, |K\C|, |K\(B intersect C)|).
# Try adaptive separation instead of averaging coordinatewise worst cases:
# for EVERY nonnegative normal lambda it suffices to find ONE smaller cap
# guaranteeing lambda.L >= lambda.need. Separation then gives a convex
# mixture of actual whole-exterior colorings satisfying all four demands.
need = np.array([3,1,1,2],dtype=int)
pairs = list(combinations(range(4),2))
cross = [(0,2),(0,3),(1,2),(1,3)]
def flag(u,v):
    return 1 << pairs.index(tuple(sorted((u,v))))

def loads(s):
    k = (s&3)==0
    return (int(k),int(k and not s&4),int(k and not s&8),int(k and s&12!=12))

def smaller_caps():
    atlas = nx.graph_atlas_g()
    for n in range(6):
        for G in atlas:
            if len(G)!=n or any(d>3 for _,d in G.degree()) or any(nx.triangles(G).values()):
                continue
            ed = tuple(sorted(tuple(sorted(e)) for e in G.edges))
            comps = list(nx.connected_components(G))
            autos = [tuple(f[j] for j in range(n))+(-1,) for f in
                     nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
            for p in product(range(-1,n),repeat=4):
                if any(not 2<=G.degree(j)+p.count(j)<=3 for j in G):
                    continue
                if any(all(v not in p for v in C) for C in comps):
                    continue
                if any(tuple(f[v] for v in p)<p for f in autos):
                    continue
                free = [j for j in range(4) if p[j]<0]
                match = [()]+[(e,) for e in combinations(free,2)]
                if len(free)==4:
                    match.extend([((0,1),(2,3)),((0,3),(1,2))])
                for direct in match:
                    H = nx.cycle_graph(4)
                    H.add_edges_from((-1,j) for j in range(4))
                    H.add_edges_from((4+i,4+j) for i,j in ed)
                    H.add_edges_from((i,4+j) for i,j in enumerate(p) if j>=0)
                    H.add_edges_from(direct)
                    if nx.check_planarity(H)[0]:
                        yield n,ed,p,direct

caps = sorted(smaller_caps(),key=lambda g:(g[0],-len(g[3]),g))
local = []
for n,ed,p,direct in caps:
    independent = [I for I in range(1<<n) if all(not(I>>i & I>>j & 1) for i,j in ed)]
    cols = []
    for s in range(16):
        if any(s>>i & s>>j & 1 for i,j in direct):
            continue
        forbid = sum(1<<j for j in set(p[i] for i in range(4) if s>>i&1) if j>=0)
        fit = {I for I in independent if not I&forbid}
        cols.extend((s,I) for I in sorted(fit) if all(
            (I|(1<<j)) not in fit for j in range(n) if not I>>j&1))
    s = np.array([a for a,I in cols],dtype=int)
    E = np.array([np.ones(len(s),dtype=int)]+[(s>>i)&1 for i in range(4)])
    B = np.array([[-(I>>i&1) for a,I in cols] for i in range(n)],dtype=int).reshape(n,len(s))
    C = np.array([loads(a) for a in s],dtype=int).T
    P = np.array([((s>>u)&(s>>v)&1) for u,v in pairs])
    same = sum(flag(i,j) for i,j in pairs if p[i]>=0 and p[i]==p[j])
    chords = sum(flag(*e) for e in direct)
    local.append((same,chords,E,B,C,P))
print("disk cap library",len(caps),"new vertices 0 through 5; removed vertices 6",flush=True)

def prim(row):
    row = tuple(map(int,row))
    g = reduce(gcd,map(abs,row),0)
    return tuple(x//g for x in row) if g else row

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def integer(xs):
    q = [F(float(x)).limit_denominator(10**7) for x in xs]
    d = lcm(*(v.denominator for v in q))
    return d,np.array([int(v*d) for v in q],dtype=object)

unit = [tuple(int(i==j) for i in range(4)) for j in range(4)]
popular = Counter()
firstcert = {}
total_lp = 0

def test_case(adj,near,far):
    global total_lp
    ready = {}
    saved = {}
    used = Counter()
    leaves = 0
    calls = 0
    for j,(same,chords,E,B,C,P) in enumerate(local):
        if same&adj or chords&~far:
            continue
        keep = ~np.any(P[[k for k in range(6) if adj>>k&1]],axis=0)
        ix = [k for k in range(6) if near>>k&1]
        Bs = np.vstack((B,-P[ix,:]))[:,keep]
        rhs = [-3]*len(B)+[-1]*len(ix)
        ready[j] = E[:,keep],Bs,C[:,keep],np.array(rhs,dtype=int)

    def minimize(j,w):
        nonlocal calls
        global total_lp
        if (j,w) not in saved:
            if monotonic()>deadline or calls>=6500:
                raise TimeoutError
            E,B,C,b = ready[j]
            d = [8,3,3,3,3]
            c = np.array(w,dtype=float)@C
            res = linprog(c,A_eq=E,b_eq=d,A_ub=B if len(B) else None,
                          b_ub=b if len(B) else None,method="highs-ds")
            calls+=1
            total_lp+=1
            if res.success:
                saved[j,w] = (res.fun-dot(w,need),res)
            else:
                assert res.status==2,res.message
                saved[j,w] = (float("-inf"),None)
        return saved[j,w]

    def exact(j,w):
        E,B,C,b = ready[j]
        _,res = minimize(j,w)
        assert res is not None
        js = np.flatnonzero(res.x>0)
        den,x = integer(res.x[js])
        d = np.array([8,3,3,3,3])
        assert min(x)>=0 and list(E[:,js]@x)==[int(v)*den for v in d]
        assert all(t<=int(v)*den for t,v in zip(B[:,js]@x,b))
        g = tuple(int(v)-den*int(a) for v,a in zip(C[:,js]@x,need))
        yd,y = integer(np.r_[res.eqlin.marginals,res.ineqlin.marginals])
        assert all(t<=0 for t in y[5:])
        cost = np.array(w,dtype=object)@C
        assert all(u<=yd*v for u,v in zip(y[:5]@E+y[5:]@B,cost))
        assert F(dot(w,g),den)==F(int(y[:5]@d+y[5:]@b),yd)-dot(w,need)
        return prim(g)

    def rec(V,rows,depth):
        nonlocal leaves
        if depth>=24:
            return False,("depth",depth)
        center = prim(tuple(map(sum,zip(*V))))
        best = None
        examined = 0
        order = sorted(ready,key=lambda j:(-used[j],-popular[j],j))
        for j in order:
            val,_ = minimize(j,center)
            if val < -1e-8:
                continue
            opt = [minimize(j,v)[0] for v in V]
            good = sum(x>=-1e-8 for x in opt)
            if good==len(V):
                if all(dot(v,exact(j,v))>=0 for v in V):
                    used[j]+=1
                    leaves+=1
                    return True,None
            if best is None or good>best[0]:
                best = good,j,V[min(range(len(V)),key=lambda t:opt[t])]
            examined+=1
            if examined>=8:
                break
        if best is None:
            return False,("uncovered normal",center)
        _,j,v = best
        normal = exact(j,v)
        signed = [dot(normal,r) for r in V]
        if not (min(signed)<0<max(signed)):
            return False,("no strict split",center)
        # Intersect a cone in R^4 with each halfspace. New extreme rays
        # only arise on 2-faces, i.e. pairs with two independent common
        # active normals. Keep all old rays on the appropriate side.
        border = set()
        for i,a in enumerate(V):
            if signed[i]<=0:
                continue
            for k,b0 in enumerate(V):
                if signed[k]>=0:
                    continue
                common = [r for r in rows if dot(r,a)==dot(r,b0)==0]
                if not any(any(h[p]*t[q]!=h[q]*t[p] for p,q in pairs)
                           for h,t in combinations(common,2)):
                    continue
                border.add(prim([signed[i]*v0-signed[k]*u for u,v0 in zip(a,b0)]))
        assert border or any(s==0 for s in signed)
        for sign in (-1,1):
            W = sorted(border|{r for r,s in zip(V,signed) if sign*s>=0})
            ok,why = rec(W,rows+[tuple(sign*t for t in normal)],depth+1)
            if not ok:
                return False,why
        return True,None

    try:
        ok,why = rec(unit,unit,0)
    except TimeoutError:
        return False,("budget",calls),leaves
    if ok:
        popular.update(used)
        firstcert.setdefault((adj,near,far),(leaves,[(caps[j],ct) for j,ct in used.items()]))
    return ok,why,leaves

# Start with no assumptions about distance-two pairs beyond those implied
# by the existing edges. If that fails, resolve the other pairs as either
# having a common neighbor (overlap >=1) or allowing a direct new edge.
for D in (3,6,9,1,2):
    if monotonic()>deadline:
        break
    adj = sum(flag(*e) for i,e in enumerate(cross) if D>>i&1)
    G = nx.Graph()
    G.add_nodes_from(range(4))
    G.add_edges_from(e for i,e in enumerate(cross) if D>>i&1)
    intrinsic = sum(flag(u,v) for u,v in pairs if not G.has_edge(u,v) and set(G[u])&set(G[v]))
    ok,why,n = test_case(adj,intrinsic,0)
    print("cross pattern",D,"without extra distance assumptions",ok,
          "proved cones",n,"if not certified",why,flush=True)
    if ok:
        continue
    free = [i for i in range(6) if not((adj|intrinsic)>>i&1)]
    counts = Counter()
    pending = []
    for s in range(1<<len(free)):
        if monotonic()>deadline:
            break
        near = intrinsic|sum(1<<i for k,i in enumerate(free) if s>>k&1)
        far = 63^(near|adj)
        ok,why,n = test_case(adj,near,far)
        counts["certified" if ok else "open"]+=1
        if not ok:
            pending.append((near,far,why))
    print("cross pattern",D,"refinement count",1<<len(free),"results",dict(counts),
          "open (near bits,far bits,reason)",pending,flush=True)

print("distance bit order",pairs,"exactly certified cases",len(firstcert),
      "LP calls incl. heuristic scans",total_lp,"elapsed",round(monotonic()-start,1))
if firstcert:
    key = min(firstcert,key=lambda k:(firstcert[k][0],k))
    print("smallest certificate (adj,near,far), cone leaves and cap use",key,firstcert[key])
print("Only a complete cone cover is a minimal-counterexample reduction."
      " An uncovered normal or an exhausted budget is not a graph obstruction.")
```

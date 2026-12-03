```python
from itertools import combinations
from collections import defaultdict, Counter
from math import gcd, lcm
import sympy as sp

S8 = [(0,-1),(3,-1),(-4,0),(0,0),(6,0),(-1,1),(2,1),(0,2)]
S10 = S8 + [(-2,0),(4,0)]
S14 = [(-5,-5),(5,-5),(-1,-2),(1,-2),(-2,-1),(-1,-1),(2,-1),
       (-2,1),(-1,1),(2,1),(-1,2),(1,2),(-5,5),(5,5)]
S16 = S14 + [(-3,-3),(3,3)]
S18 = S16 + [(-3,3),(3,-3)]

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def primitive(v):
    g = gcd(*v)
    if not g:
        return v
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x//g for x in v)

def planar_classes(P):
    D = defaultdict(list)
    for i,j in combinations(range(len(P)),2):
        x,y = sub(P[j],P[i])
        if not (x or y):
            continue
        if x < 0 or (x == 0 and y < 0):
            x,y,i,j = -x,-y,j,i
        s = gcd(x,y)
        D[x//s,y//s].append((i,j,s))
    return D

def nlines(N, edges):
    par = list(range(N))
    def root(i):
        while i != par[i]:
            i = par[i]
        return i
    n = N
    for i,j in edges:
        a,b = root(i),root(j)
        if a != b:
            par[a] = b
            n -= 1
    return n

def restrict(H, v):
    # Integer parameterization onto ker(v), also for real parameters.
    p = next(i for i,x in enumerate(v) if x)
    return [tuple(v[p]*h[i]-v[i]*h[p] for i in range(len(v)) if i != p)
            for h in H]

def explicit_certificate(P,H):
    # If a generic branch passes, moment-curve specialization eventually
    # avoids all finitely many nonzero linear forms. Verify actual counts.
    def cross(a,b):
        x,y,z = a
        u,v,w = b
        return (y*w-z*v,z*u-x*w,x*v-y*u)
    def dot(a,b):
        return sum(x*y for x,y in zip(a,b))
    for t in range(1,10001):
        V = [(*p,sum(x*t**i for i,x in enumerate(h))) for p,h in zip(P,H)]
        if len(set(V)) != len(V):
            continue
        D = {primitive(sub(b,a)) for a,b in combinations(V,2)}
        nh = Counter(len({cross(d,p) for p in V}) for d in D)
        if any(c%2 for c in nh):
            continue
        U = {primitive(cross(d,e)) for d,e in combinations(D,2)}
        mh = Counter(len({dot(p,u) for p in V}) for u in U)
        if all(c%2 == 0 for c in mh):
            print("COUNTEREXAMPLE:",V,"generic m:",len(V),
                  "secant n histogram:",sorted(nh.items()),
                  "cross-normal m histogram:",sorted(mh.items()),flush=True)
            return
    raise RuntimeError("generic pass not yet specialized")

def solve(B,A):
    # A lists the two double sites, or is empty for the singleton lift.
    n = len(B)
    P = B + [B[i] for i in A]
    N = len(P)
    d = n-3+len(A)
    mid = [sp.zeros(1,d) for _ in B]
    rad = [sp.zeros(1,d) for _ in B]
    for i in range(3,n):
        mid[i][i-3] = 1
    for k,i in enumerate(A):
        rad[i][n-3+k] = 1
    equations = []
    for E in planar_classes(B).values():
        sites = {a for i,j,s in E for a in (i,j)}
        two = len(E) == 2
        triple = len(E) == 3 and len(sites) == 3 and not sites.intersection(A)
        if two or triple:
            i,j,s = E[0]
            k,l,t = E[1]
            equations.append(t*(mid[j]-mid[i])-s*(mid[l]-mid[k]))
            if two:
                equations.append(t*(rad[i]+rad[j])-s*(rad[k]+rad[l]))
    K = sp.Matrix.vstack(*equations).nullspace()
    cols = [v*lcm(*(int(x.q) for x in v)) for v in K]
    Z = [m-r for m,r in zip(mid,rad)] + [mid[i]+rad[i] for i in A]
    H = [tuple(int((z*v)[0]) for v in cols) for z in Z]
    D = planar_classes(P)
    Eall = [(i,j,P[j][0]-P[i][0],P[j][1]-P[i][1])
            for i,j in combinations(range(N),2) if P[i] != P[j]]
    stats, tests, first = Counter(), Counter(), []
    def visit(H,depth):
        stats["nodes"] += 1
        stats["max_depth"] = max(stats["max_depth"],depth)
        if any(H[i] == H[n+k] for k,i in enumerate(A)):
            stats["forced_coincidence"] += 1
            return
        if not any(any(h) for h in H):
            stats["coplanar_m1"] += 1
            return
        best = None
        def consider(label,values,w):
            nonlocal best
            branches = {primitive(sub(v,w)) for v in values if v != w}
            if best is None or len(branches) < len(best[1]):
                best = (label,branches)
        for ab, E in sorted(D.items()):
            L = lcm(*(s for i,j,s in E))
            groups = defaultdict(list)
            for i,j,s in E:
                w = tuple((L//s)*x for x in sub(H[j],H[i]))
                groups[w].append((i,j))
            for w,edges in groups.items():
                m = nlines(N,edges)
                if m%2:
                    # An even specialization must acquire a new parallel
                    # edge from this same planar class; other classes cannot join.
                    consider(("line",ab,edges[0],m),groups,w)
            if best and not best[1]:
                break
        if best is None:
            # Vertical secants and pairs with parallel planar projections
            # give horizontal normals (already even on these bases).
            for e,f in combinations(Eall,2):
                i,j,a,b = e
                k,l,c,d = f
                z = a*d-b*c
                if not z:
                    continue
                g,h = sub(H[j],H[i]),sub(H[l],H[k])
                levels = set()
                for (x,y),v in zip(P,H):
                    levels.add(tuple((c*y-d*x)*q+(b*x-a*y)*r+z*s
                                     for q,r,s in zip(g,h,v)))
                if len(levels)%2:
                    branches = {primitive(sub(u,v)) for u,v in combinations(levels,2)}
                    if best is None or len(branches)<len(best[1]):
                        best = (("plane",(i,j),(k,l),len(levels)),branches)
                if best and not best[1]:
                    break
        if best is None:
            stats["generic_pass"] += 1
            explicit_certificate(P,H)
            return
        label,branches = best
        if depth == 0:
            first.append((label,len(branches)))
        tests[label[0],len(branches)] += 1
        for v in sorted(branches):
            visit(restrict(H,v),depth+1)
    visit(H,0)
    print(f"S{n} doubles={A} initial dimension={len(K)} root={first}",
          "stats=",dict(stats),"failed tests (type,children)=",dict(tests),flush=True)

for B,extra in [(S8,[]),(S10,[(8,9)]),(S14,[]),
                (S16,[(14,15)]),(S18,[(14,15),(16,17)])]:
    for A in [()]+extra:
        solve(B,A)
```

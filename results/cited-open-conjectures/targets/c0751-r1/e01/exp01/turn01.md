```python
from collections import defaultdict, Counter
from itertools import combinations
from math import gcd
from pysat.solvers import Solver

S8 = [(0,-1),(3,-1),(-4,0),(0,0),(6,0),(-1,1),(2,1),(0,2)]
def A(k):
    return ([(3*i-1,-1) for i in range(-k,k+2)] +
            [(2*i-1,0) for i in range(-3*k-2,3*k+4) if i != 1] +
            [(3*i+1,1) for i in range(-k-1,k+1)] + [(-1,2)])

def primitive(a,b,c):
    g = gcd(gcd(a,b),c)
    if not g:
        return None
    if (a,b,c) < (0,0,0):
        g = -g
    return a//g,b//g,c//g

def search(F,k):
    P = sorted((x,y,z) for x,y in F for z,h in A(k) if h == y)
    n = len(P)
    covers = defaultdict(list)
    for i,(x,y,z) in enumerate(P,1):
        covers['xy',x,y].append(i)
        covers['yz',y,z].append(i)
    def m(Q,u):
        return len({sum(v*t for v,t in zip(p,u)) for p in Q})
    print("grid",len(F),k,n,"full/trim checks",
          [m(Q,u) for Q in (P,[p for p in P if p[:2]!=(11,0) or abs(p[2])<=7])
           for u in [(1,0,-1),(1,100,1)]],flush=True)

    # Every mask satisfying the two shadows is admitted, without window restrictions.
    # Cache nontrivial generic-line level blocks by secant and affine line.
    sec = defaultdict(dict)
    for j,(x,y,z) in enumerate(P):
        for i in range(j):
            X,Y,Z = P[i]
            d = primitive(x-X,y-Y,z-Z)
            a,b,c = d
            h = (b*z-c*y,c*x-a*z,a*y-b*x)
            sec[d][h] = sec[d].get(h,0) | (1<<i) | (1<<j)

    # Find sparse intersection cuts. If each noncollinear triple normal to u
    # lies at a different level, the second-order parity correction is exactly
    # XOR of the three-site ANDs. This is obtained from m(u) by cancelling
    # the generic parity and the single-tie-line corrections through u.
    cap = 12
    tris = {}
    for h,(x,y,z) in enumerate(P):
        for j in range(h):
            X,Y,Z = P[j]
            a,b,c = X-x,Y-y,Z-z
            for i in range(j):
                I,J,K = P[i]
                d,e,f = I-x,J-y,K-z
                U,V,W = b*f-c*e,c*d-a*f,a*e-b*d
                if U == 0 or W == 0:
                    continue
                u = primitive(U,V,W)
                if u not in tris:
                    tris[u] = []
                arr = tris[u]
                if arr is not None:
                    if len(arr) == cap:
                        tris[u] = None
                    else:
                        arr.append((u[0]*x+u[1]*y+u[2]*z,(i+1,j+1,h+1)))
    small = sorted((len(arr),u,[t for _,t in arr]) for u,arr in tris.items()
                   if arr and len({l for l,_ in arr}) == len(arr))
    print("secants",len(sec),"oblique triangle normals",len(tris),
          "isolated-triple cuts",dict(sorted(Counter(t for t,_,_ in small).items())),flush=True)

    with Solver(name='cadical195',bootstrap_with=covers.values()) as s:
        fresh = n
        def var():
            nonlocal fresh
            fresh += 1
            return fresh
        gatecache = {}
        def gate(xs,op):
            key = op,tuple(xs)
            if key not in gatecache:
                t = gatecache[key] = var()
                if op == 'and':
                    for x in xs: s.add_clause([-t,x])
                    s.add_clause([t]+[-x for x in xs])
                else:
                    for x in xs: s.add_clause([t,-x])
                    s.add_clause([-t]+list(xs))
            return gatecache[key]
        def even(xs):
            xs = sorted(x for x,c in Counter(xs).items() if c%2)
            if not xs: return
            v = xs[0]
            for w in xs[1:-1]:
                t = var()
                for C in ([-v,-w,-t],[v,w,-t],[v,-w,t],[-v,w,t]):
                    s.add_clause(C)
                v = t
            if len(xs)==1: s.add_clause([-v])
            else:
                s.add_clause([-v,xs[-1]])
                s.add_clause([v,-xs[-1]])
        def check(label):
            s.conf_budget(18000)
            r = s.solve_limited()
            print(label, {True:"SAT",False:"UNSAT",None:"budget"}[r],flush=True)
            return r is False

        even(range(1,n+1))
        for lim,prev in [(1,0),(3,1),(12,3)]:
            for t,u,tt in small:
                if prev < t <= lim:
                    if t == 1: s.add_clause([-x for x in tt[0]])
                    else: even([gate(v,'and') for v in tt])
            if check("generic + isolated triples <= "+str(lim)): return

        for d,blocks in sorted(sec.items(),key=lambda item:len(item[1])):
            terms = []
            for B in blocks.values():
                vs = tuple(i+1 for i in range(n) if B>>i&1)
                if len(vs)==2:
                    terms.append(gate(vs,'and'))
                else:
                    terms.extend(vs)
                    terms.append(gate(vs,'or'))
            even(terms)
        if check("plus all nonintersection tie-line parities"): return
        print("not excluded by these necessary cuts",flush=True)

for footprint,k in [(S8,1),(A(1),1),(S8,2),(S8,3)]:
    search(footprint,k)
```

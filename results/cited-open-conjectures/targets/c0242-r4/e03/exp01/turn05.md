```python
from itertools import permutations
from collections import defaultdict
from time import monotonic
import sympy as sp

r, d = sp.symbols("r d")
P = lambda x: sp.Poly(x, r, d, domain=sp.ZZ)
one, R, D = P(1), P(r), P(d)

def primitive(f):
    return f.primitive()[1]

def project(e, bridge, short):
    # Gaps d,e,1,1,1 in arbitrary order; no equation crosses the d-gap.
    g = [one]*5
    g[bridge], g[short] = D, P(e)
    x = [P(0)]
    for v in g:
        x.append(x[-1]+v)
    H = [sp.prod(x[max(i,j)]-x[min(i,j)] for j in range(6) if j!=i)
         for i in range(6)]
    L = [one+R*t for t in x]
    unit = [i for i in range(5) if i not in (bridge,short)]
    Z = {}
    for i in unit:
        v = H[i+1]*L[i]
        u = H[i]*L[i+1]+v
        h = v.gcd(u)
        Z[i] = v.exquo(h), u.exquo(h)
    a,b,c = unit
    va,ua = Z[a]
    vb,ub = Z[b]
    vc,uc = Z[c]
    U = (x[b]-x[a])*ua*ub
    def T(y):
        return (x[b]-y)*va*ub+(y-x[a])*vb*ua
    # z(y)=(A+1+y)/(n+1)=T(y)/U, as fixed by the first two unit gaps.
    F = primitive(T(x[c])*uc-U*vc)
    i = short
    t = [T(x[i]+j) for j in range(e)]
    Q = primitive(H[i]*L[i+1]*sp.prod(t)
                  - (-1)**(e+1)*H[i+1]*L[i]*sp.prod(U-v for v in t))
    if F.is_zero or Q.is_zero:
        return "identity", (F.is_zero,Q.is_zero)
    G = F.gcd(Q)
    # Discard only components certified impossible: these factors are
    # nonzero at every admissible solution, including r=0.
    forbidden = U*uc*(vb*ua-va*ub)*sp.prod(L)
    while G.total_degree():
        h = G.gcd(forbidden)
        if not h.total_degree():
            break
        F,Q = F.exquo(h),Q.exquo(h)
        G = F.gcd(Q)
    exceptional = set()
    if G.degree(r)>0:
        return "shared slope component",sp.factor(G.as_expr())
    if G.degree(d)>0:
        exceptional = {int(z) for z in sp.Poly(G.as_expr(),d).ground_roots()
                       if z.is_Integer and z>=1}
        F,Q = F.exquo(G),Q.exquo(G)
    if F.degree(r)==0:
        h = sp.Poly(F.as_expr(),d)
    elif Q.degree(r)==0:
        h = sp.Poly(Q.as_expr(),d)
    else:
        h = F.resultant(Q)
    if h.is_zero:
        return "zero projection", None
    h = primitive(h)
    roots = exceptional | {int(z) for z in h.ground_roots() if z.is_Integer and z>=1}
    return "projected",(h.degree(),sorted(roots))

start = monotonic()
for e in range(2,9):
    cases = defaultdict(list)
    for i,j in permutations(range(5),2):
        if (i,j)>(4-i,4-j):
            continue
        tag,out = project(e,i,j)
        if tag=="projected":
            degree,roots = out
            cases[tuple(roots)].append(((i,j),degree))
        else:
            print("RETAIN",e,i,j,tag,out,flush=True)
        if monotonic()-start>210:
            break
    print("short gap",e,"projection roots: (bridge,short) and projection degree",
          dict(cases),"elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>210:
        break
```

```python
from math import factorial
from fractions import Fraction
import sympy as sp

x = sp.symbols("t")
tops = [tuple(range(n-1, 0, -2)) for n in range(12, 17)]
cap = tops[-1]
h = len(cap)

def states(p=()):
    if len(p) == h:
        yield p
    else:
        b = min(cap[len(p)], max(0, p[-1]-1)) if p else cap[0]
        for z in range(b+1):
            yield from states(p+(z,))

ss = list(states())
ix = {s:i for i,s in enumerate(ss)}
def idx(s):
    return ix[s+(0,)*(h-len(s))]
edges = [[] for _ in cap]
for i,s in enumerate(ss):
    for r,a in enumerate(s):
        if not a:
            break
        if r == h-1 or not s[r+1] or a-1 > s[r+1]:
            edges[r].append((i,ix[s[:r]+(a-1,)+s[r+1:]]))

def polys(mu):
    v = [0]*len(ss)
    v[idx(mu)] = 1
    d = [sum(s)-sum(mu) for s in tops]
    pos = list(map(idx,tops))
    counts = [[] for _ in tops]
    for k in range(max(d)+1):
        for i,j in enumerate(pos):
            if k <= d[i]:
                counts[i].append(v[j])
        if k == max(d):
            break
        w = v.copy()
        for row in edges:
            for j,i in row:
                w[j] += w[i]
        v = [a-b for a,b in zip(w,v)]
    out = []
    for c in counts:
        # Horner in the falling-factorial basis, scaled by d!.
        den = factorial(len(c)-1)
        p = sp.Poly(0,x,domain=sp.ZZ)
        for k in reversed(range(len(c))):
            p = p*sp.Poly(x-k,x) + c[k]*(den//factorial(k))
        out.append(p)
    return out

F,Q = polys((3,)),polys((2,1))
for n,p,q in zip(range(12,17),F,Q):
    print("n =", n)
    for name,poly in [('F',p),('Q',q)]:
        rest = poly.primitive()[1]
        roots = {}
        for r in range(n):
            divisor = sp.Poly(x+r,x)
            while rest.eval(-r) == 0:
                rest = rest.exquo(divisor)
                roots[-r] = roots.get(-r,0)+1
        print(name, "multiplicities at integer roots:",roots,
              "residual degree:",rest.degree(),
              "residual factors (degree, multiplicity):",
              [(s.degree(),e) for s,e in rest.factor_list()[1]],
              "all residual coefficients positive:",all(a>0 for a in rest.all_coeffs()))
        if rest.degree() <= 8:
            print("primitive residual:",rest.as_expr())
    print(flush=True)
```

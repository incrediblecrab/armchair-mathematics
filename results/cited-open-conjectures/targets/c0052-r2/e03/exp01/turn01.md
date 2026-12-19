```python
import sympy as s
from functools import lru_cache
from collections import Counter

X, Y, Z, t, z = s.symbols("X Y Z t z")
V = (X, Y, Z)
D = lambda q: sum(s.diff(q, v) for v in V)
H = X*Y + Y*Z + Z*X
K = X*Y*Z

# A^2 = X + 2xyz*u + (H + X*(Y+Z))*u^2 + O(u^3), cyclically.
# Multiply the Taylor expansion of Q(A^2,B^2,C^2) by A/x or BC/(yz).
def pair(q, odd):
    v0, cross = (3*X+Y+Z, 2*X*(Y+Z)) if odd else (Y+Z, 2*Y*Z)
    Uq = sum(v*(X+Y+Z-v)*s.diff(q, v) for v in V)
    return s.Poly(v0*q + (H+cross)*D(q) + Uq + 2*K*D(D(q)), *V)

# Independent coefficient extraction using A=x+uBC, B=y+uAC, C=z+uAB.
@lru_cache(None)
def mon(e, r):
    if not r:
        return {e: 1}
    if not any(e):
        return {}
    j = next(i for i in range(3) if e[i])
    f = list(e)
    f[j] -= 1
    result = Counter()
    for k, c in mon(tuple(f), r).items():
        g = list(k)
        g[j] += 1
        result[tuple(g)] += c
    for i in range(3):
        if i != j:
            f[i] += 1
    result.update(mon(tuple(f), r-1))
    return dict(result)

@lru_cache(None)
def F(p):
    if not p:
        return {(1,0,0): 1}
    out = Counter()
    for e, a in F(p[:-1]).items():
        for k, b in mon(e, p[-1]).items():
            out[k] += a*b
    return dict(out)

@lru_cache(None)
def Q(p):
    odd = sum(p) % 2
    shift = (1-odd, odd, odd)
    out = {}
    for e, a in F(p).items():
        assert tuple(i % 2 for i in e) == shift
        out[tuple(i//2 for i in e)] = a
    return s.Poly.from_dict(out, V)

def compositions(n):
    if n == 0:
        yield ()
    for j in range(1, min(n,3)+1):
        for p in compositions(n-j):
            yield p+(j,)

def variations(signs):
    return sum(a != b for a,b in zip(signs, signs[1:]))

def sturm(p):
    seq = p.to_field().sturm()
    signs = [int(s.sign(f.LC())) for f in seq]
    return (variations([a*(-1)**f.degree() for a,f in zip(signs,seq)]),
            variations(signs))

@lru_cache(None)
def pencil(terms):
    p = s.Poly.from_dict({(j,k):a for (i,j,k),a in terms}, (t,z))
    p = s.Poly(p.as_expr(), t)
    assert p.LC() == 1
    if not p.degree():
        return (0, 0, (), None)
    disc = p.discriminant()
    if disc == 0:
        p = p.sqf_part()
        assert p.LC() == 1
        disc = p.discriminant()
    delta = s.Poly(disc,z).sqf_part()
    eps = s.Rational(1,4)
    while True:
        bounds = [ab for ab,m in delta.intervals(eps=eps)] if delta.degree() else []
        if all(a[1] < b[0] for a,b in zip(bounds,bounds[1:])):
            break
        eps /= 4
    samples = ([bounds[0][0]-1] +
               [(a[1]+b[0])/2 for a,b in zip(bounds,bounds[1:])] +
               [bounds[-1][1]+1]) if bounds else [s.Integer(0)]
    counts = []
    fail = None
    for v in samples:
        h = s.Poly(p.as_expr().subs(z,v),t)
        assert h.degree() == p.degree() and h.gcd(h.diff()).degree() == 0
        lo,hi = sturm(h)
        counts.append(lo-hi)
        if lo-hi != h.degree() and fail is None:
            fail = (v, h.all_coeffs(), lo, hi)
    return (p.degree(),len(bounds),tuple(counts),fail)

def check(p):
    return pencil(tuple(Q(p).terms()))

def rows(p):
    f = Q(p)
    ans = []
    for i in range(f.degree(X)+1):
        h = s.Poly(sum(a*t**j for (k,j,l),a in f.terms() if k==i),t)
        if not h.is_zero:
            g = h.sqf_part()
            lo,hi = sturm(g)
            ans.append((i,h.degree(),g.degree(),lo-hi))
            if lo-hi < g.degree():
                print("ROW COUNTEREXAMPLE:",p,i,h.all_coeffs(),g.all_coeffs(),lo,hi)
    return ans

stats = Counter()
hist = Counter()
first = {}
for n in range(9):
    for p in compositions(n):
        ext = p+(2,)
        assert pair(Q(p).as_expr(),n%2) == Q(ext)
        before,after = check(p),check(ext)
        stats[n%2, before[3] is None, after[3] is None] += 1
        hist[after[0],after[1],after[2]] += 1
        if after[3] is not None and (n%2,before[3] is None) not in first:
            first[n%2,before[3] is None] = ext
            print("FAILED PENCIL",p,"->",ext,"before",before,"after",after,
                  "Q =",Q(ext).as_expr(),flush=True)
print("prefix parity / stable before / stable after:",dict(stats))
print("post-pair (generic square-free degree, real discriminant cuts, interval counts):", dict(hist))
print("distinct pencils evaluated:",pencil.cache_info().currsize)
for p in first.values():
    for tail in [(),(1,),(2,),(3,),(1,2),(2,1),(2,2)]:
        print("rows (i,degree,sqf degree,real count)",p+tail,rows(p+tail))
for p in [(2,2),(1,2,2),(3,1,2),(2,3,2)]:
    f = s.Poly(Q(p).as_expr().subs({X:1,Y:t,Z:z}),t)
    print("example",p,"pencil", f.as_expr(),"discriminant",s.factor(f.discriminant()),"test",check(p))
```

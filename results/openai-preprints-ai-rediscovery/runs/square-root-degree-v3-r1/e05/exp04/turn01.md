```python
from collections import Counter
from fractions import Fraction as F
import sympy as s

m = s.Symbol("m")
word = 0xe0ecea7f01a8c8f8
n = 6
N = 1 << n
v = [2*((word >> x) & 1)-1 for x in range(N)]
w = [sum(v[x]*(-1)**((x & u).bit_count()) for x in range(N)) for u in range(N)]
assert max(u.bit_count() for u in range(N) if w[u]) == 3
assert all((4*a) % N == 0 for a in w)
a = [4*t//N for t in w]

def canonical(h):
    return min(tuple(h), tuple(-t for t in h))

profiles = {}
for flip in range(N):
    for out in (1, -1):
        g, hs = [0]*4, [[0]*3 for _ in range(n)]
        for u, c in enumerate(a):
            if not c:
                continue
            c *= out * (-1)**((u & flip).bit_count())
            k = u.bit_count()
            g[k] += c
            for i in range(n):
                if u >> i & 1:
                    hs[i][k-1] += c
        key = (tuple(g), tuple(sorted(canonical(h) for h in hs)))
        profiles.setdefault(key, (flip, out))

def ivmul(i, j):
    vals = [x*y for x in i for y in j]
    return min(vals), max(vals)

def ivpoly(a, i):
    z = (F(0), F(0))
    for c in reversed(a):
        l, r = ivmul(z, i)
        z = (l+c, r+c)
    return z

def ivabs(i):
    l, r = i
    return (0 if l <= 0 <= r else min(abs(l), abs(r)), max(abs(l), abs(r)))

def ivgain(g, hs, i):
    l, r = ivpoly(g, i)
    js = [ivabs(ivpoly(h, i)) for h in hs]
    k = ivmul((max(0,4+l),4+r), (sum(x for x,y in js),sum(y for x,y in js)))
    return (k[0]**2/256, k[1]**2/256)

def expr(a):
    return sum(c*m**k for k,c in enumerate(a))

eq_cache = {}
rows = []
tally = Counter()
for (g, hs), orient in profiles.items():
    if g not in eq_cache:
        eq = s.Poly((4+expr(g))**2-32*(1+m), m)
        assert not eq.is_zero
        eq_cache[g] = (eq, eq.intervals(inf=-1, sup=1, eps=s.Rational(1,2**42)))
    eq, roots = eq_cache[g]
    for (l,r), mult in roots:
        if l == r and abs(l) == 1:
            tally["boundary"] += 1
            continue
        assert -1 <= l <= r <= 1
        score = ivgain(g,hs,(F(l),F(r)))
        if score[0] <= 6 <= score[1]:
            # Exact equality detection, including a partial vanishing at a cycle.
            sf = eq.sqf_part()
            def sign_at(p):
                pp = s.Poly(p,m)
                if pp.is_zero or (l == r and pp.eval(l) == 0):
                    return 0
                if l != r and sf.gcd(pp).count_roots(l,r):
                    return 0
                if l == r:
                    return s.sign(pp.eval(l))
                L,R = l,r
                while pp.count_roots(L,R):
                    L,R = sf.refine_root(L,R,eps=(R-L)/4)
                return s.sign(pp.eval((L+R)/2))
            H = sum(sign_at(expr(h))*expr(h) for h in hs)
            test = sign_at(((4+expr(g))*H)**2-6*256)
        else:
            test = 1 if score[0] > 6 else -1
        tally[{-1:"below",0:"equal",1:"above"}[test]] += 1
        rows.append((score, orient, g, hs, (l,r), eq.as_expr(), mult))
print("orientations, profiles, mean responses:", 2*N, len(profiles),len(eq_cache))
print("profile/root counts:",dict(tally))
if rows:
    top = max(rows,key=lambda row:row[0][0])
    lb = top[0][0]
    ub = max(row[0][1] for row in rows)
    print("rigorous squared-gain maximum bracket (millionths):",
          (lb*10**6).__floor__(), (ub*10**6).__ceil__())
    print("top lower-bound witness: orientation, 4G, canonical 4-partials, root interval, equation, multiplicity")
    print(top[1:])
```

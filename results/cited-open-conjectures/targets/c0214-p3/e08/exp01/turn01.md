```python
from math import comb, factorial
from fractions import Fraction
from collections import Counter
import numpy as np
import sympy as sp

BS, US, SS = (4, 6, 8), (1, 2, 3), range(6)

def shape(b, u, s, m):
    lam = (b+9+m, b+7+m, b+5+m) + tuple(5-i+(i<s) for i in range(5))
    mu = (7+u+m, 6+m, 5, 0, 0, 0, 0, 0)
    return [(i, i+a, i+c-1) for i, (a, c) in enumerate(zip(mu, lam), 1)]

class Ideals:
    def __init__(self, rows):
        masks, above, self.bits = [0], {}, {}
        for i, lo, hi in rows:
            options = [(0, 0)]
            add = need = 0
            for j in range(lo, hi+1):
                bit = 1 << len(self.bits)
                self.bits[i, j] = bit
                add |= bit
                need |= above.get(j, 0)
                above[j] = bit
                options.append((add, need))
            masks = [p | a for p in masks for a, n in options if p & n == n]
        self.masks = masks
        self.idx = {p: i for i, p in enumerate(masks)}
        self.edges = []
        for bit in self.bits.values():
            ds = [i for i, p in enumerate(masks) if p & bit and (p ^ bit) in self.idx]
            ss = [self.idx[masks[i] ^ bit] for i in ds]
            self.edges.append((np.array(ss, dtype=np.intp), np.array(ds, dtype=np.intp)))

    def advance(self, f, reverse=False):
        # Each inclusion has exactly one path adding its new cells in row-major order.
        if reverse:
            for a, b in reversed(self.edges):
                f[a] += f[b]
        else:
            for a, b in self.edges:
                f[b] += f[a]

    def start(self, reverse=False):
        f = np.zeros(len(self.masks), dtype=object)
        f[-1 if reverse else 0] = 1
        return f

    def index(self, rows):
        return self.idx[sum(self.bits[i,j] for i, lo, hi in rows for j in range(lo, hi+1))]

    def marked_counts(self, mark, K):
        bit = self.bits[mark]
        has = np.array([i for i, p in enumerate(self.masks) if p & bit], dtype=np.intp)
        f, g = self.start(), self.start(True)
        fs, gs = [f[has]], [g[has]]
        totals = [0]
        for k in range(1, K+1):
            self.advance(f)
            self.advance(g, True)
            fs.append(f[has])
            gs.append(g[has])
            totals.append(f[-1])
        out = {}
        for k in range(1, K+1):
            # At level v, the sublevel ideal contains mark iff its entry is <= v.
            cdf = [0] + [int(fs[v] @ gs[k-v]) for v in range(1, k+1)]
            assert cdf[-1] == totals[k]
            out[k] = [c-a for a, c in zip(cdf, cdf[1:])]
            assert min(out[k]) >= 0
        return out

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a, b in zip(v, v[1:])]
    return out

def full_coeffs(values):
    C = differences(values)
    d = len(C)-1
    D = factorial(d)
    p = [C[d]]
    for j in reversed(range(d)):
        p = [D//factorial(j)*C[j]-j*p[0]] + [
            a-j*b for a,b in zip(p,p[1:])
        ] + [p[-1]]
    assert p[0] == 0
    slope = sum((Fraction((-1)**(j-1)*C[j],j) for j in range(1,d+1)), Fraction())
    assert slope == Fraction(p[1], D)
    return p, slope, C

base, checks, base_signs = {}, {}, Counter()
for m in (0, 1, 2, 3):
    for u in US:
        g = Ideals(shape(8,u,5,m))
        targets = {}
        for b in BS:
            for s in SS:
                rows = shape(b,u,s,m)
                targets[b,s] = (g.index(rows), sum(hi-lo+1 for _,lo,hi in rows))
        f = g.start()
        K = max(d for _,d in targets.values()) if m < 2 else 4
        vals = {key:[0] for key in targets}
        for k in range(1,K+1):
            g.advance(f)
            for key,(idx,d) in targets.items():
                if k <= d:
                    vals[key].append(f[idx])
        for (b,s),v in vals.items():
            if m >= 2:
                checks[b,u,s,m] = v
                continue
            p, slope, C = full_coeffs(v)
            base[b,u,s,m] = slope
            base_signs.update((a>0)-(a<0) for a in p[1:])
            if min(p[1:]) < 0:
                print("BASE HIT", (b,u,s,m), "d! coefficients", p, "C", C, flush=True)

print("Base coefficient signs (-1,0,+1):", dict(base_signs), flush=True)
for m in (0,1):
    print("Base minimum at m =",m,min((v,k) for k,v in base.items() if k[-1]==m))
for s in SS:
    print("s =",s,"m=0 slopes for u=1, b=4,6,8:",
          [str(base[b,1,s,0]) for b in BS])

K = max(2*b+18-u+s for b in BS for u in US for s in SS)+1
left, right = {}, {}
for s in SS:
    rows = [(i,lo,min(9,hi)) for i,lo,hi in shape(4,1,s,2) if lo<=9]
    left[s] = Ideals(rows).marked_counts((3,9), K)
for b in BS:
    for u in US:
        rows = [(i,max(lo,10),hi) for i,lo,hi in shape(b,u,0,2) if hi>=10]
        right[b,u] = Ideals(rows).marked_counts((3,10), K)

x = sp.Symbol("x")  # x = m-2
X = sp.Poly(x, x, domain=sp.QQ)
results, hits = {}, []
for s in SS:
    for b in BS:
        for u in US:
            r = 2*b+18-u+s
            weights = {}
            for k in range(1,r+2):
                A, B = left[s][k], right[b,u][k]
                weights[k] = [sum(a*z for a,z in zip(A,B[q:])) for q in range(k)]
            def omega(n,k):
                return sum(w*comb(n+q,q) for q,w in enumerate(weights[k]))
            for n in (0,1):
                assert [omega(n,k) for k in range(1,5)] == checks[b,u,s,n+2][1:]
            def scaled(n):
                h = b+2+n
                return sum((-1)**(k-1)*comb(r+1,k)*factorial(k-1)*
                           (factorial(h+r)//factorial(h+k-1))*omega(n,k)
                           for k in range(1,r+2))
            v = [scaled(n) for n in range(r+2)]
            diff = differences(v)
            assert diff[-1] == 0
            P = sp.Poly(0,x,domain=sp.QQ)
            basis = sp.Poly(1,x,domain=sp.QQ)
            for j,a in enumerate(diff[:-1]):
                P += basis*a
                basis = (basis*(X-j)).mul_ground(sp.Rational(1,j+1))
            assert P.eval(r+1) == v[-1]

            # Cancel only known strictly positive denominator factors before isolation.
            N, den = P, []
            for c in range(b+2,b+2+r+1):
                q, rem = N.div(X+c)
                if rem.is_zero:
                    N = q
                else:
                    den.append(c)
            if N.is_zero:
                raise ArithmeticError(("identically zero slope", b,u,s))
            intervals = N.intervals(inf=0, eps=sp.Rational(1,4))
            probes = {0}
            for (lo,hi),mult in intervals:
                probes.update(range(max(0,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
            bad = [i for i in sorted(probes) if N.eval(i)<0]
            if bad:
                m = bad[0]+2
                rows = shape(b,u,s,m)
                lam = tuple(hi-i+1 for i,lo,hi in rows)
                mu = tuple(lo-i for i,lo,hi in rows[:3])
                slope = Fraction(scaled(m-2)*factorial(b+m-1),factorial(b+m+r))
                hits.append((b,u,s,m))
                print("NEGATIVE", (b,u,s,m), lam, mu, slope, flush=True)
            results[b,u,s] = (N,tuple(den),len(intervals),P.degree())

for s in SS:
    rr = [results[b,u,s] for b in BS for u in US]
    eq = all(results[b,1,s][:2]==results[b,u,s][:2] for b in BS for u in US)
    print("s =",s,"nonnegative-real root counts",dict(Counter(a[2] for a in rr)),
          "decay powers",dict(Counter(len(den)-N.degree() for N,den,_,_ in rr)),
          "independent of u:",eq,
          "positive-monomial numerators:",sum(all(v>0 for v in N.all_coeffs()) for N,_,_,_ in rr))
    if s <= 2:
        N,den,_,_ = results[4,1,s]
        print("  b=4,u=1: numerator =",sp.factor(N.as_expr()),"denominator offsets in x =",den)
print("families:",len(results),"scaled degree range:",
      (min(a[3] for a in results.values()),max(a[3] for a in results.values())),
      "hits:",hits, flush=True)
```

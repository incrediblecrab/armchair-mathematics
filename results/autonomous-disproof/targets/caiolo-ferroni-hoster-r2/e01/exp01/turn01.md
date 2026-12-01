```python
from collections import defaultdict
import sympy as sp

x, t, m = sp.symbols("x t m")  # m = n - 4
pairs = [3 << (2*i) for i in range(4)]
nonbases = {pairs[i] | pairs[j] for i, j in [(0,1), (0,2), (0,3), (1,2), (1,3)]}
bases = [b for b in range(256) if b.bit_count() == 4 and b not in nonbases]
vr = [max((s & b).bit_count() for b in bases) for s in range(256)]
vf = [s for s in range(256) if all(vr[s | (1 << i)] > vr[s]
      for i in range(8) if not s & (1 << i))]
print("Vamos flats by rank:", [sum(vr[s] == k for s in vf) for k in range(5)])

def compute(n):
    uf = (1 << n) - 1
    top = 255 | (uf << 8)
    rank = {v | (u << 8): vr[v] + min(4, u.bit_count())
            for v in vf for u in range(uf + 1)
            if (u.bit_count() < 4 or u == uf) and vr[v] + min(4, u.bit_count()) <= 6}
    rank[top] = 7
    flags = {0: {0: 1}}
    aug = {0: [1]}
    for F in sorted(rank, key=rank.get):
        if not F:
            continue
        r = rank[F]
        bit = 0 if F == top else 1 << (r-1)
        counts = defaultdict(int)
        sums = [[0]*(k+1) for k in range(r)]
        U = (F-1) & F
        while True:
            if U in rank:
                for mask, a in flags[U].items():
                    counts[mask | bit] += a
                row = sums[rank[U]]
                for i, a in enumerate(aug[U]):
                    row[i] += a
            if U == 0:
                break
            U = (U-1) & F
        flags[F] = counts

        # Independent incidence calculation: invert C_UF=(-1)^d(1+x+...+x^d)
        # along its bottom row (Prop. 4.6), then recover H* (Prop. 4.7).
        aF = [0]*(r+1)
        for k, row in enumerate(sums):
            d = r-k
            for i, a in enumerate(row):
                for h in range(d+1):
                    aF[i+h] -= (-1)**d * a
        aug[F] = aF
        if F == top:
            H = aF.copy()
            for k, row in enumerate(sums):
                d = r-k
                for i, a in enumerate(row):
                    H[i+d] += (-1)**d * a

    beta = [flags[top][mask] for mask in range(64)]
    for i in range(6):
        for mask in range(64):
            if mask & (1 << i):
                beta[mask] -= beta[mask ^ (1 << i)]
    g = [0]*4
    for S in range(32):
        if not S & (S << 1):
            g[S.bit_count()] += beta[63 ^ S]
    check = sp.Poly(sum(a*x**j*(1+x)**(6-2*j) for j, a in enumerate(g)), x)
    assert H == [check.nth(i) for i in range(8)]
    print("n =", n, "gamma =", g, "H* ascending =", H[:7])
    return g

samples = [compute(n) for n in range(4, 8)]
g = [sp.interpolate([(i, row[j]) for i, row in enumerate(samples)], m).expand()
     for j in range(4)]
print("6*gamma_j in m=n-4:", [sp.expand(6*p) for p in g])
G = sum(p*t**j for j, p in enumerate(g))
D = sp.Poly(sp.discriminant(G, t), m)
print("disc degree, disc at n=4:", D.degree(), D.eval(0))
print("disc shifted coefficients all positive:", all(c > 0 for c in D.all_coeffs()))
print("smallest shifted disc coefficient:", min(D.all_coeffs()))
print("disc root isolation on m>=0:", D.intervals(inf=0, eps=sp.Rational(1, 1000)))
print("leading-coefficient root isolation on m>=0:",
      sp.Poly(g[3], m).intervals(inf=0, eps=sp.Rational(1, 1000)))

def certifies_sign(p, s):
    q = sp.Poly(s*p, m)
    return q.eval(0) > 0 and all(c >= 0 for c in q.all_coeffs())

points = [-sp.Integer(2)**e for e in [0,-1,-2,-3,-4,-5,1,2,-6,-7,-8,3,4,-9,-10]]
pos = [u for u in points if certifies_sign(G.subs(t, u), 1)]
neg = [v for v in points if certifies_sign(G.subs(t, v), -1)]
bracket = next(((u, v) for u in pos for v in neg if u < v), None)
if bracket:
    for z in (*bracket, 0):
        q = sp.Poly(G.subs(t, z), m)
        scale, integral = q.clear_denoms()
        print("t =", z, "; scale =", scale, "; scaled Gamma ascending in m =",
              integral.all_coeffs()[::-1])
```

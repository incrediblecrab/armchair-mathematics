```python
from itertools import product
from collections import Counter
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

# Pairs A,B,C,D occupy consecutive pairs of coordinates.
T = list(product(range(3), repeat=8))
bad = {15, 51, 195, 60, 204}
twor = np.array([2*(min(4, S.bit_count()) - (S in bad))
                 for S in range(256)], dtype=np.int16)
outside = np.array([[1-((S >> i) & 1) for S in range(256)]
                    for i in range(8)], dtype=np.int16)
ranks = dict(zip(T, map(int, (np.array(T, dtype=np.int16) @ outside + twor).min(axis=1))))
flats = [t for t in T if all(ranks[t[:i]+(a+1,)+t[i+1:]] > ranks[t]
                             for i, a in enumerate(t) if a < 2)]

def canonical(t):
    pairs = [tuple(sorted(t[i:i+2])) for i in (0, 2, 4, 6)]
    return sum(sorted(pairs[:2]) + sorted(pairs[2:]), ())

reps = sorted({canonical(t) for t in flats}, key=lambda t: (ranks[t], t))
idx = {t: j for j, t in enumerate(reps)}
orbit = {t: idx[canonical(t)] for t in flats}
r = [ranks[t] for t in reps]
assert reps[0] == (0,)*8 and reps[-1] == (2,)*8 and r[-1] == 8
print("flat profiles by rank:", sorted(Counter(map(ranks.get, flats)).items()))
print("number of symmetry orbits:", len(reps))

edges = []
for j, t in enumerate(reps):
    C = Counter()
    for s in product(*(range(a+1) for a in t)):
        if s == t or s not in orbit:
            continue
        i = orbit[s]
        assert r[i] < r[j]
        p = sum(s[k] == 1 and t[k] == 2 for k in range(4))
        q = sum(s[k] == 1 and t[k] == 2 for k in range(4, 8))
        C[i,p,q] += 1
    edges.append([(i, r[j]-r[i], p, q, c) for (i,p,q), c in C.items()])

def gamma(m, n):
    weight = [[m**p*n**q for q in range(5)] for p in range(5)]
    F = [[1]]
    for j in range(1, len(reps)):
        R = r[j]
        B = [[0]*(R-d+1) for d in range(R+1)]
        for i, d, p, q, c in edges[j]:
            mult = c*weight[p][q]
            for k, v in enumerate(F[i]):
                B[d][k] += mult*v
        f = [0]*(R+1)
        for d in range(1, R+1):
            sign = (-1)**(d+1)
            for k, v in enumerate(B[d]):
                for a in range(d+1):
                    f[k+a] += sign*v
        assert f == f[::-1]
        F.append(f)
    # Proposition 4.7: H_top = F_top + sum_{s<top} F_s (-x)^d.
    h = F[-1][:]
    for d in range(1, 9):
        for k, v in enumerate(B[d]):
            h[k+d] += (-1)**d*v
    assert h.pop() == 0 and h == h[::-1]
    g = []
    for k in range(4):
        g.append(h[k]-sum(v*comb(7-2*i, k-i) for i,v in enumerate(g)))
    assert all(h[k] == sum(v*comb(7-2*i, k-i) for i,v in enumerate(g)
                           if 0 <= k-i <= 7-2*i) for k in range(8))
    return g

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

samples = {(m,n): gamma(m,n) for m in range(3,8) for n in range(3,8)}
for key in [(3,3),(3,7),(7,3),(7,7)]:
    print("m,n; gamma ascending; discriminant:", key, samples[key], disc(samples[key]))
print("sample discriminant signs:", Counter(sp.sign(disc(g)) for g in samples.values()))

# Shifted monomial basis u=m-3, v=n-3. A flag chooses at most one
# singleton per line, so the grid uniquely determines each coefficient.
u,v = sp.symbols("u v")
W = sp.Matrix([[a**b for b in range(5)] for a in range(5)]).inv()
G = []
for k in range(4):
    C = W * sp.Matrix([[samples[i+3,j+3][k] for j in range(5)] for i in range(5)]) * W.T
    G.append(sp.Poly.from_dict({(i,j): C[i,j] for i,j in product(range(5), repeat=2)
                                if C[i,j]}, (u,v), domain=sp.ZZ))
assert [int(g.eval({u:5,v:7})) for g in G] == gamma(8,10)

def stats(P):
    cs = P.coeffs()
    return (P.degree_list(), len(cs), sum(1 for c in cs if c < 0),
            min(cs), P.nth(0,0))

D = disc(G)
print("stats = (bidegree, nonzero count, negative count, least nonzero coefficient, constant)")
for i,g in enumerate(G):
    print("gamma", i, stats(g))
print("shifted discriminant:", stats(D))

# Seek two fixed rational gamma-root separators valid on the entire quadrant.
powers = sorted(set().union(*(g.monoms() for g in G)))
rows = [tuple(int(g.nth(*p)) for g in G) for p in powers]
def signstats(z):
    p,q = z.numerator,z.denominator
    cs = [a*q**3+b*p*q*q+c*p*p*q+d*p**3 for a,b,c,d in rows]
    return min(cs),max(cs),cs[powers.index((0,0))]
rats = sorted({Fraction(-p,q) for p in range(1,49) for q in range(1,49)},
              key=lambda z: (abs(z.numerator)+z.denominator, z.denominator))
pos,neg = [],[]
for z in rats:
    lo,hi,c0 = signstats(z)
    if lo >= 0 and c0 > 0:
        pos.append(z)
    if hi <= 0 and c0 < 0:
        neg.append(z)
    sep = next(((a,b) for a in pos for b in neg if a < b), None)
    if sep:
        print("uniform sign separators (z, min/max/constant of q^3 Gamma(z)):",
              [(str(z),signstats(z)) for z in sep])
        break
else:
    print("no common coefficientwise separators found in rational scan")

if any(c < 0 for c in D.coeffs()):
    def at(m,n):
        U,V = m-3,n-3
        pw = [U**i*V**j for i,j in powers]
        return [sum(w*row[k] for w,row in zip(pw,rows)) for k in range(4)]
    sizes = list(range(3,101)) + [200,500,1000,10**4,10**6,10**12]
    for m,n in product(sizes,repeat=2):
        g = at(m,n)
        if disc(g) < 0:
            assert g == gamma(m,n)
            print("COUNTEREXAMPLE:", m,n,g,disc(g))
            break
    else:
        print("no negative discriminant in extended scan of",len(sizes)**2,"pairs")
```

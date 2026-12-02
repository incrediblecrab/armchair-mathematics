```python
from math import comb
from itertools import accumulate
import sympy as S

m, z = S.symbols("m z")

def gammas(R, q, first):
    b, T = [1], [[1]]
    out = {}
    for r in range(1, R + 1):
        a = 1 + (r - 1)*q
        b = [u + a*v for u, v in zip([0] + b, b + [0])]
        # Each weighted transition adds b[k]*T[k]*(x + ... + x^(r-k-1)).
        diff = [0]*(r + 1)
        for k in range(r - 1):
            for j, v in enumerate(T[k]):
                c = b[k]*v
                diff[j + 1] += c
                diff[j + r - k] -= c
        T.append(list(accumulate(diff))[:r])
        if r < first:
            continue
        H = T[r].copy()
        for k in range(r):
            for j, v in enumerate(T[k]):
                H[j] += b[k]*v
        assert H == H[::-1] and H[0] == b[0]
        g = []
        for j in range((r - 1)//2 + 1):
            c = H[j]
            g.append(c)
            for s in range(r - 2*j):
                H[j + s] -= c*comb(r - 1 - 2*j, s)
        assert not any(H)
        out[r] = g
    return out

# Each chain ending at corank 0 has m-degree at most r-1:
# b[i,k] has degree <= i-k, with the sharper bound i-1 at k=0.
samples = {q: gammas(7, q, 7)[7] for q in range(2, 10)}
G = [S.interpolate([(q, samples[q][j]) for q in range(2, 9)], m).expand()
     for j in range(4)]
assert [v.subs(m, 9) for v in G] == samples[9]
D = S.Poly(S.discriminant(sum(v*z**j for j, v in enumerate(G)), z), m)
print("rank 7 gamma (ascending, factored):", [S.factor(v) for v in G])
print("rank 7 discriminant:", S.factor(D.as_expr()))
print("disc degree, min coefficient, min coefficient after shift m=1+u:",
      D.degree(), min(D.all_coeffs()), min(D.shift(1).all_coeffs()), flush=True)

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    P = S.Poly.from_list(g[::-1], z, domain=S.ZZ).primitive()[1]
    def chain(p):
        a, b = p, p.diff().primitive()[1]
        seq = [a]
        while not b.is_zero:
            seq.append(b)
            # Making the divisor leading-positive makes prem a positive
            # multiple of the ordinary remainder, as Sturm's rule requires.
            c = -a.prem(b if b.LC() > 0 else -b)
            a, b = b, c.primitive()[1]
        return seq
    seq = chain(P)
    if seq[-1].degree() > 0:
        P = P.sqf_part()
        seq = chain(P)
    vL = variations([S.sign(f.LC())*(-1)**f.degree() for f in seq])
    vR = variations([S.sign(f.TC()) for f in seq])
    return P.degree(), vL, vR

orders = [*range(1, 21), 32, 64, 100, 1000, 10**6]
stats, failures = {}, []
for q in orders:
    for r, g in gammas(25, q, 8).items():
        d, vL, vR = sturm(g)
        stats.setdefault(r, set()).add((d, vL, vR))
        if vL - vR != d or g[0] == 0:
            failures.append((r, q, g, d, vL, vR))
        if (q == 1 and r in (8, 9, 10, 11)) or (q == 3 and r in (8, 9, 11)):
            print("r,m,gamma ascending,sqf degree,V(-inf),V(0):",
                  r, q, g, d, vL, vR, flush=True)
print("orders:", orders)
print("by rank: distinct (sqf degree,V(-inf),V(0)):", stats)
print("failures:", failures)
```

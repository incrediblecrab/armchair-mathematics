```python
from itertools import product
from math import comb, prod
from fractions import Fraction

E = list(product(range(3), repeat=3))
types = sorted((sum(k) + (2 if D == 7 else int(D != 0)), D, k)
               for D in (0, 1, 2, 4, 7) for k in E
               if sum(k) + (2 if D == 7 else int(D != 0)) <= 6)
ranks = [[i for i, t in enumerate(types) if t[0] == r] for r in range(7)]
edges = []
for i, (r, D, k) in enumerate(types):
    for j, (s, F, l) in enumerate(types):
        if r >= s or D & ~F or any(a > b for a, b in zip(k, l)):
            continue
        m = prod(comb(2-a, b-a) for a, b in zip(k, l))
        e = tuple(0 if F & (1 << c) else l[c]-k[c] for c in range(3))
        edges.append((i, j, m, e))

def gamma(n, audit=False):
    powers = {e: prod(a**b for a, b in zip(n, e)) for e in E}
    incoming = [[[] for _ in range(7)] for _ in types]
    outgoing = [[] for _ in types]
    for i, j, m, e in edges:
        w = m * powers[e]
        incoming[j][types[i][0]].append((i, w))
        outgoing[i].append((j, w))
    dp = [{0: 1}]
    f = [1]
    for mask in range(1, 64):
        r = mask.bit_length()
        prev = mask ^ (1 << (r-1))
        v = dp[prev]
        p = prev.bit_length()
        row = {j: sum(w*v[i] for i, w in incoming[j][p]) for j in ranks[r]}
        dp.append(row)
        f.append(sum(row.values()))
    h = f[:]
    for k in range(6):
        for m in range(64):
            if m & (1 << k):
                h[m] -= h[m ^ (1 << k)]
    g = [0]*4
    for m in range(32):
        if not (m & (m << 1)):
            g[m.bit_count()] += h[63 ^ m]

    if audit:
        # Z_q(s,t)=q^d zeta(s,t); the twisted reverse kernel is Z_{-x}^{-1} Z_{-1}.
        # The defining inverse therefore gives ((x Z_{-x}-Z_{-1})/(x-1)) H* = Z_{-x}.
        # Solve the top column at seven integers, independently of flag h.
        for x in range(7):
            a = [(-1)**d * sum(x**b for b in range(d+1)) for d in range(8)]
            H = [0]*len(types)
            for i in reversed(range(len(types))):
                r = types[i][0]
                H[i] = ((-x)**(7-r) - a[7-r]
                        - sum(w*a[types[j][0]-r]*H[j] for j, w in outgoing[i]))
            assert H[0] == sum(g[k]*x**k*(1+x)**(6-2*k) for k in range(4))
    return tuple(g)

G = {e: gamma(tuple(v+2 for v in e), audit=(e == (0,1,2))) for e in E}
# Twice the coefficients of the three Lagrange basis polynomials at 0,1,2.
L = ((2,-3,1), (0,4,-2), (0,-1,1))
C = {}
for b in E:
    z = [sum(prod(L[e[i]][b[i]] for i in range(3))*G[e][k] for e in E)
         for k in range(4)]
    assert all(v % 8 == 0 for v in z)
    C[b] = tuple(v//8 for v in z)
assert all(C[b] == C[tuple(sorted(b))] for b in E)
print("Gamma at sizes (2,3,4), independently audited:", G[0,1,2])
print("Shifted monomial exponent (up to permutation): gamma coefficients, ascending")
for b in E:
    if b == tuple(sorted(b)):
        print(b, C[b])

def mul(A, B):
    R = {}
    for (a,b,c), v in A.items():
        for (d,e,f), w in B.items():
            t = (a+d,b+e,c+f)
            R[t] = R.get(t,0) + v*w
    return R

p = [{b: C[b][i] for b in E} for i in range(4)]
disc = {}
for m, factors in [(1,(1,1,2,2)), (-4,(0,2,2,2)), (-4,(1,1,1,3)),
                   (-27,(0,0,3,3)), (18,(0,1,2,3))]:
    R = {(0,0,0): m}
    for i in factors:
        R = mul(R,p[i])
    for b,v in R.items():
        disc[b] = disc.get(b,0) + v
print("Shifted discriminant: positive, zero, negative, min, max, constant",
      sum(v>0 for v in disc.values()),sum(v==0 for v in disc.values()),
      sum(v<0 for v in disc.values()),min(disc.values()),max(disc.values()),disc[0,0,0])

# Try to certify all sizes with two common rational separators, avoiding the discriminant.
Q = sorted({Fraction(a,b) for a in range(1,65) for b in range(1,65)},
           key=lambda z:(z.numerator+z.denominator,z.denominator))
columns = set(C.values())
def vals(q):
    a,b = -q.numerator,q.denominator
    return [sum(c[k]*a**k*b**(3-k) for k in range(4)) for c in columns]
neg = [q for q in Q if max(vals(q)) < 0]
pos = [q for q in Q if min(vals(q)) > 0]
pair = next(((s,t) for s in neg for t in pos if t>s), None)
if pair:
    for q in pair:
        print("At t =", -q, "cleared column values range from",min(vals(q)),"to",max(vals(q)))
else:
    print("No common strict separator pair in rational grid.")
```

```python
from collections import Counter
from functools import cache
from math import comb
import sympy as sp

bottom = (2, 5, 0)
top = (0, 0, 0)

@cache
def partitions(mask):
    if not mask:
        return ((),)
    pivot = mask & -mask
    rest = mask ^ pivot
    sub = rest
    out = []
    while True:
        out.extend((pivot | sub,) + p for p in partitions(rest ^ sub))
        if not sub:
            return tuple(out)
        sub = (sub - 1) & rest

@cache
def successors(state):
    # Counts of left-only, right-only, and mixed nonzero blocks.
    l, r, b = state
    n = l + r + b
    full = (1 << n) - 1
    mixed = ((1 << b) - 1) << (l + r)
    left = ((1 << l) - 1) | mixed
    right = (((1 << r) - 1) << l) | mixed
    out = Counter()
    survive = full
    while True:
        for p in partitions(survive):
            if len(p) == n:
                continue
            if any(g.bit_count() > 1 and not (g & left and g & right) for g in p):
                continue
            nl = sum(not (g & right) for g in p)
            nr = sum(not (g & left) for g in p)
            target = (nl, nr, len(p) - nl - nr)
            out[target, survive.bit_count() - len(p)] += 1
        if not survive:
            return out
        survive = (survive - 1) & full

def gamma(m):
    @cache
    def flags(state):
        if state == top:
            return {0: 1}
        f = Counter()
        for (target, e), count in successors(state).items():
            bit = 0 if target == top else 1 << (6 - sum(target))
            weight = count * m**e
            for mask, a in flags(target).items():
                f[mask | bit] += weight * a
        return f

    f = flags(bottom)
    assert f[0] == 1 and f[1] == 7 + 10*m
    h = [f[i] for i in range(64)]
    for bit in (1, 2, 4, 8, 16, 32):
        for i in range(64):
            if i & bit:
                h[i] -= h[i ^ bit]
    g = [0]*4
    for s in range(32):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[63 ^ s]
    return g

m = sp.Symbol('m')
values = [gamma(i) for i in range(9)]
assert values[0] == [1, 114, 720, 272]
G = [sp.Poly(sp.interpolate([(i, values[i][k]) for i in range(2, 9)], m), m)
     for k in range(4)]
assert all([p.eval(i) for p in G] == values[i] for i in range(9))
assert G[0] == sp.Poly((1+m)*(1+2*m)**5 - m*(1+m)**5, m)

# Independent check at m=2 from the incidence-algebra definitions. Z[i,j]
# sums zeta over upper flats of type j for one fixed lower flat of type i.
states = {bottom}
for n in range(7, 0, -1):
    for a in list(states):
        if sum(a) == n:
            states.update(t for t, e in successors(a))
states = sorted(states, key=lambda a: (-sum(a), a))
idx = {a: i for i, a in enumerate(states)}
N = len(states)
Z = sp.eye(N)
for i, a in enumerate(states):
    for (b, e), c in successors(a).items():
        Z[i, idx[b]] += c * 2**e
mu = Z.inv()
for x in range(2, 9):
    mu_rev = sp.zeros(N)
    for i, a in enumerate(states):
        for j in range(i, N):
            mu_rev[i,j] = mu[i,j] * x**(sum(a)-sum(states[j]))
    chi_rev = mu_rev * Z
    H = [0]*(N-1) + [1]
    for i in reversed(range(N-1)):
        H[i] = sum((-1)**(sum(states[i])-sum(states[j])) * chi_rev[i,j] * H[j]
                   for j in range(i+1, N)) / sp.Integer(x-1)
    assert H[0] == sum(c*x**k*(1+x)**(6-2*k) for k,c in enumerate(values[2]))

print("gamma_k coefficients in ascending powers of m:")
for k,p in enumerate(G):
    print(k, [p.nth(j) for j in range(7)])
print("m=2 gamma:", values[2])
print("m=2 H coefficients ascending:",
      [sum(c*comb(6-2*k,j-k) for k,c in enumerate(values[2]) if 0 <= j-k <= 6-2*k)
       for j in range(7)])
d,c,b,a = G
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
shift = D.shift(2)
print("disc degree, disc(2), leading coefficient:", D.degree(), D.eval(2), D.LC())
print("disc(m+2): min coefficient, number nonpositive:",
      min(shift.all_coeffs()), sum(1 for v in shift.all_coeffs() if v <= 0))
if not all(v > 0 for v in shift.all_coeffs()):
    intervals = D.intervals(eps=sp.Rational(1,8), inf=2)
    print("discriminant root intervals in [2,infinity):", intervals)
    probes = {2}
    for (lo,hi), mult in intervals:
        probes.update(range(max(2, int(sp.floor(lo))-1), int(sp.ceiling(hi))+2))
    for i in sorted(probes):
        if D.eval(i) <= 0:
            print("candidate m, gamma, discriminant:", i, [p.eval(i) for p in G], D.eval(i))
```

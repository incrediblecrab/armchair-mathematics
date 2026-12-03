```python
from itertools import combinations, permutations
from functools import cache
from fractions import Fraction
from math import prod

E = range(8)
ALL = 255
s = 1001
p = 1000003

def parity(seq):
    return (-1) ** sum(a > b for a, b in combinations(seq, 2))

v = [(1, i, i*i, i**3+j) for i in range(4) for j in range(2)]
perms = [(q, parity(q)) for q in permutations(range(4))]
ch = {}
for I in combinations(E, 4):
    det = sum(sign * prod(v[I[j]][q[j]] for j in range(4)) for q, sign in perms)
    ch[I] = (det > 0) - (det < 0)
assert ch[4, 5, 6, 7] == 0
ch[4, 5, 6, 7] = 1

@cache
def chi(I):
    return parity(I) * ch.get(tuple(sorted(I)), 0)

# Full signed Grassmann-Pluecker axiom, including overlapping I,J.
for I in combinations(E, 3):
    for J in combinations(E, 5):
        signs = {(-1)**k * chi(I+(e,)) * chi(J[:k]+J[k+1:])
                 for k, e in enumerate(J)} - {0}
        assert not signs or signs == {-1, 1}, (I, J, signs)

def mask(I):
    return sum(1 << i for i in I)

bases = [mask(I) for I in ch if ch[I]]
rank = [max((m & b).bit_count() for b in bases) for m in range(256)]
flats = [m for m in range(256)
         if all(rank[m | (1 << i)] > rank[m] for i in E if not m & (1 << i))]
assert all(rank[mask(I)] == 2 for I in combinations(E, 2))

@cache
def mu(a, b):
    if a == b:
        return 1
    return -sum(mu(a, c) for c in flats if a & c == a and c & b == c and c != b)

def beta(a, b):
    return (-1)**(rank[b]-rank[a]-1) * sum(
        mu(a, c)*(rank[b]-rank[c]) for c in flats if a & c == a and c & b == c)

net = {}
for f in flats:
    if f in (0, ALL):
        continue
    w = beta(0, f)*beta(f, ALL)
    m, exponent = (ALL ^ f, w) if f & 1 else (f, -w)
    net[m] = net.get(m, 0) + exponent
net = {m: e for m, e in net.items() if e}
d = [-net[1 << i] for i in range(1, 8)]
print("Net flat exponents:", {tuple(i for i in E if m >> i & 1): e
                              for m, e in sorted(net.items())})
assert d == [7, 7, 7, 8, 8, 8, 8]
assert {m:e for m,e in net.items() if m.bit_count() > 1} == {254:7, 240:1}

coc = set()
for I in combinations(E, 3):
    pos = mask(i for i in E if chi(I+(i,)) > 0)
    neg = mask(i for i in E if chi(I+(i,)) < 0)
    if pos | neg:
        coc.update(((pos, neg), (neg, pos)))

T, U = [], []
for tmask in range(1, 256, 2):  # positive-sign mask; bit 0 is infinity
    compatible = [a | b for a, b in coc if not (a & ~tmask or b & tmask)]
    covered = 0
    for support in compatible:
        covered |= support
    if covered == ALL:  # conformal cocircuits compose to this tope
        T.append(tmask)
        if any(not (support & 1) for support in compatible):
            U.append(tmask)
print("Feasible, unbounded, bounded:", len(T), len(U), len(T)-len(U))
print("Bounded positive-sign masks:", sorted(set(T)-set(U)))
assert len(T)-len(U) == beta(0, ALL)

fixed = [2, 3, 5, 7, 11, 13]
mon = [prod(b for i, b in enumerate(fixed, 1) if m >> i & 1) for m in range(256)]

def det_scaled(labels, t):
    # A = 1001 V(t) on the specified principal block. Integer Bareiss elimination.
    entry = [z * (t if m & 128 else s) for m, z in enumerate(mon)]
    A = [[entry[i ^ j] for j in labels] for i in labels]
    n = len(A)
    prev = sign = 1
    for k in range(n-1):
        if not A[k][k]:
            h = next((h for h in range(k+1, n) if A[h][k]), None)
            if h is None:
                return 0
            A[k], A[h] = A[h], A[k]
            sign = -sign
        row = A[k]
        pivot = row[k]
        for i in range(k+1, n):
            r = A[i]
            c = r[k]
            for j in range(k+1, n):
                r[j] = (pivot*r[j]-c*row[j]) // prev
        prev = pivot
    return sign*A[-1][-1]

# Both determinants are even in t: changing its sign conjugates by tope sign at 7.
# Hence det_scaled(labels,t) is a polynomial in x=t^2 of degree <= len(labels)//2.
K = prod((1-b*b)**e for b, e in zip(fixed, d))
scale = s**(len(T)-len(U))
def normalization(x):
    return K * Fraction(s*s-x, s*s)**d[-1]

degree_bound = max(len(U)//2 + d[-1], len(T)//2 + 8)
xs = [t*t for t in range(degree_bound+1)]
num = [det_scaled(U, t) for t in range(len(xs))]
den = [det_scaled(T, t) for t in range(len(xs))]
bad = [x for x,u,vv in zip(xs,num,den)
       if scale*normalization(x)*u != (1-900*x)**7*(1-x)*vv]
print("Cross-multiplied degree bound in x, distinct evaluations, mismatches:",
      degree_bound, len(xs), bad)

def derivative_at_one(values, degree):
    # Exact Lagrange derivative in x at the node xs[1]=1.
    nodes = xs[:degree+1]
    h = [prod(x-y for y in nodes if y != x) for x in nodes]
    return sum(Fraction(h[1]*(values[i]-values[1]), h[i]*(1-x))
               for i, x in enumerate(nodes) if i != 1)

assert den[1] != 0
u, vv = num[1], den[1]
ux = derivative_at_one(num, len(U)//2)
vx = derivative_at_one(den, len(T)//2)
ratio = Fraction(u, vv)
H = scale*normalization(1)*ratio
Ht = 2*scale*normalization(1)*((ux-ratio*vx)/vv - ratio*d[-1]/(s*s-1))
def mod(q):
    q = Fraction(q)
    return q.numerator * pow(q.denominator, -1, p) % p

print("H(1), H'(1), predicted slope:", H, Ht, -2*(-899)**7)
print("Modulo", p, "[det V, det V_U, (det V_U)' in t, H'] at t=1:",
      [mod(Fraction(vv, s**len(T))), mod(Fraction(u, s**len(U))),
       mod(2*ux/s**len(U)), mod(Ht)])
```

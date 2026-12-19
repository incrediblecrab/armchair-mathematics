```python
from collections import Counter
from functools import cache
from itertools import accumulate, permutations, product
from math import comb
from sympy.polys.rings import ring
from sympy import ZZ

R, q, t = ring("q,t", ZZ)
L = (4, 3, 3, 2, 2, 0)
M = (3, 3, 2, 2, 2, 2)
delta = (5, 4, 3, 2, 1, 0)
n = sum(L)
assert n == sum(M) == 14

def dominates(a, b):
    return all(x >= y for x, y in zip(accumulate(a), accumulate(b)))

def parts(total, cap, length):
    if length == 0:
        if total == 0:
            yield ()
        return
    for v in range(min(total, cap), -1, -1):
        if total - v <= (length - 1) * v:
            for tail in parts(total - v, v, length - 1):
                yield (v,) + tail

I = [v for v in parts(n, L[0], 6) if dominates(L, v) and dominates(v, M)]
assert I[0] == L and I[-1] == M
print("dominance interval size:", len(I), flush=True)

qp = [q**i for i in range(n + 1)]
tp = [t**i for i in range(n + 1)]

def eigen(a, p):
    return sum((qp[x] * tp[j] for x, j in zip(a, p)), R.zero)

E = eigen(L, delta)
hook = R.one
for i, width in enumerate(L):
    for j in range(width):
        arm = width - j - 1
        leg = sum(w > j for w in L[i+1:])
        hook *= 1 - qp[arm] * tp[leg + 1]

# Multiply the first Macdonald difference-operator eigenrelation by
# Vandermonde, then take [x^(v+delta)]. Its identity-permutation term
# has coefficient eigen(v,delta)-E; all other shapes strictly dominate v.
perms = [(p, (-1)**sum(p[i] < p[j] for i in range(6) for j in range(i+1, 6)))
         for p in permutations(delta) if p != delta]
J = {L: hook}
for v in I[1:]:
    rhs = R.zero
    for p, sign in perms:
        a = tuple(x + y - z for x, y, z in zip(v, delta, p))
        if min(a) < 0:
            continue
        rho = tuple(sorted(a, reverse=True))
        assert dominates(rho, v) and rho != v
        if rho in J:
            rhs += sign * (eigen(a, p) - E) * J[rho]
    J[v] = rhs.exquo(E - eigen(v, delta))

@cache
def hl(shape, content):
    if shape == content:
        return R.one
    if len(shape) > len(content) or not dominates(shape, content):
        return R.zero
    m = Counter(shape)
    ans = R.zero
    for b in product(*(range(y, x + 1) for x, y in zip(shape, shape[1:] + (0,)))):
        if sum(b) != sum(shape) - content[-1]:
            continue
        inner = tuple(x for x in b if x)
        w = hl(inner, content[:-1])
        for j, mult in Counter(inner).items():
            if mult == m[j] + 1:
                w = w * (1 - tp[mult])
        ans += w
    return ans

C = {}
for v in I:
    a = J[v]
    for u, c in C.items():
        if dominates(u, v):
            a = a - c * hl(tuple(filter(None, u)), tuple(filter(None, v)))
    C[v] = a

terms = [(i, j, int(a)) for (i, j), a in C[M].items()]
B = max(j for i, j, a in terms)
H = max(i for i, j, a in terms)
print("A: bidegree, nonzero, negative:", (H, B), len(terms),
      sum(a < 0 for i, j, a in terms), flush=True)

# A lies in (q-1,t-1)^14, so every specialization has a polynomial quotient.
for u in range(n):
    for v in range(n - u):
        assert sum(a * comb(i, u) * comb(j, v) for i, j, a in terms) == 0

def divide_one_minus_t(row):
    out = list(accumulate(row))
    assert out[-1] == 0
    return out[:-1]

# Deficit generating function: the l-th correction multiplies z^(l*k).
# Print the first three numerators over the research log's denominator (1-z)^9.
for ell in range(3):
    rev = {45-j: a for i, j, a in terms if i == H-ell}
    lo, hi = min(rev), max(rev)
    row = [rev.get(j, 0) for j in range(lo, hi+1)]
    for _ in range(5):
        row = divide_one_minus_t(row)
    print("deficit correction", ell, "lowest exponent", lo, "ascending numerator", row)

@cache
def quotient(k):
    row = [0] * (1 + max(k*i+j for i, j, a in terms))
    for i, j, a in terms:
        row[k*i+j] += a
    while row and row[-1] == 0:
        row.pop()
    for _ in range(n):
        row = divide_one_minus_t(row)
    return row

def coefficient(k, d):
    return sum(a * comb(d-k*i-j+13, 13) for i, j, a in terms if k*i+j <= d)

finite = Counter()
supports = []
bad = []
for k in range(1, B+1):
    row = quotient(k)
    D = len(row) - 1
    assert D == 14*k+31 and row[-1] == 1
    low = next(d for d, a in enumerate(row) if a)
    supports.append((k, low, D))
    for d, a in enumerate(row):
        finite["scanned"] += 1
        finite["positive"] += a > 0
        finite["interior zeros"] += a == 0 and d >= low
        if D-d >= 2*k:
            finite["requested scanned"] += 1
            finite["requested positive"] += a > 0
        if a < 0:
            bad.append((k, d, int(a), D-d))
    if k in {1, 2, B//2, B}:
        edge = D-2*k
        assert row[edge] == coefficient(k, edge)
        print("k, support endpoints, d at deficit 2k, coefficient:",
              k, (low, D), edge, row[edge])
print("finite counts:", dict(finite), "negative leads:", bad[:10])
print("distinct (minimum degree)/k:", sorted({(lo//k, lo % k) for k, lo, D in supports}))

# For k>B no degree with h=floor(d/k)>H can contribute. On each chamber
# the contributing monomials are fixed, so total polynomial degree is <=13.
def differences(vals):
    while vals:
        yield vals[0]
        vals = [b-a for a, b in zip(vals, vals[1:])]

counts = Counter()
leads = []
sample_bad = []

@cache
def sample(k, h, s):
    d = h*k+s
    a = coefficient(k, d)
    row = quotient(k)
    assert a == (row[d] if d < len(row) else 0)
    if a < 0:
        sample_bad.append((k, d, a, 14*k+31-d))
    return a

def record(a, chamber):
    counts[(a > 0) - (a < 0)] += 1
    if a < 0 and len(leads) < 12:
        leads.append((chamber, a))

for h in range(H+1):
    for s in range(B):
        vals = [sample(B+1+x, h, s) for x in range(14)]
        for u, a in enumerate(differences(vals)):
            record(a, ("fixed s", h, s, u))
    # s=B+x, k=B+1+x+y; take all mixed differences with u+v<=13.
    dy = [list(differences([sample(B+1+x+y, h, B+x)
                            for y in range(14-x)])) for x in range(14)]
    for v in range(14):
        for u, a in enumerate(differences([dy[x][v] for x in range(14-v)])):
            record(a, ("large s", h, u, v))

print("Newton counts (positive, zero, negative):", tuple(counts[i] for i in (1, 0, -1)))
print("negative Newton leads:", leads, "negative sample leads:", sample_bad[:10])
```

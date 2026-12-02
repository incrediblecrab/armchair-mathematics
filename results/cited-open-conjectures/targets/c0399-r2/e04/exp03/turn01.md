```python
from itertools import product
from math import gcd, lcm
from collections import Counter
from sympy import Matrix

# Lexicographic tensor coordinates; mutate black (0,3), then white (1,2).
order = (0, 3, 1, 2)
I = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))

def terms(x, k):
    # Column k of Gamma and Delta respectively, as in (2.2).
    return (1, 2)[k // 2] * x[k ^ 2], (1, 3)[k % 2] * x[k ^ 1]

def forms(A, k):
    red = tuple((1, 2)[k // 2] * a for a in A[k ^ 2])
    blue = tuple((1, 3)[k % 2] * a for a in A[k ^ 1])
    return red, blue, tuple(a - b for a, b in zip(red, blue))

def advance(A, k, winner):
    row = tuple(a - b for a, b in zip(winner, A[k]))
    return A[:k] + (row,) + A[k+1:]

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def primitive(v):
    d = gcd(*v)
    return tuple(a // d for a in v)

def replay(x):
    y = list(x)
    gaps, returns = [], []
    for s in range(10):
        for k in order:
            a, b = terms(y, k)
            gaps.append(a - b)
            y[k] = max(a, b) - y[k]
        if tuple(y) == x:
            returns.append(s + 1)
    return tuple(gaps), returns

# Each ray is (primitive integer generator, mask of tight constraints).
# Clip a full-dimensional pointed cone exactly, retaining both strict branches.
def split(rays, gap, t):
    val = [dot(v, gap) for v, _ in rays]
    pos = [i for i, a in enumerate(val) if a > 0]
    neg = [i for i, a in enumerate(val) if a < 0]
    if not pos or not neg:
        if pos or neg:
            yield bool(pos), rays
        return

    bit = 1 << t
    boundary = [(v, m | bit) for (v, m), a in zip(rays, val) if a == 0]
    for i in pos:
        vi, mi = rays[i]
        for j in neg:
            vj, mj = rays[j]
            common = mi & mj
            # Their minimal common face is 2-dimensional iff it contains
            # no third extreme ray. Only such edges generate new rays.
            if any(k != i and k != j and (m & common) == common
                   for k, (_, m) in enumerate(rays)):
                continue
            v = primitive(tuple(val[i]*b - val[j]*a for a, b in zip(vi, vj)))
            assert dot(v, gap) == 0
            boundary.append((v, common | bit))
    yield True,  [rays[i] for i in pos] + boundary
    yield False, [rays[i] for i in neg] + boundary

words = {}
prefixes = Counter()
linear_returns = Counter()
initial_dets = Counter()

def visit(t, A, rays, word):
    prefixes[t] += 1
    if t % 4 == 0 and A == I:
        linear_returns[t // 4] += 1
    if t == 40:
        # The ray sum is interior, integral, and satisfies every signed gap >= 1.
        x = tuple(sum(v[j] for v, _ in rays) for j in range(4))
        gaps, _ = replay(x)
        assert all(g >= 1 if (word >> i) & 1 else g <= -1
                   for i, g in enumerate(gaps))
        assert word not in words
        words[word] = x
        return
    k = order[t % 4]
    red, blue, gap = forms(A, k)
    for r, subcone in split(rays, gap, t):
        visit(t + 1, advance(A, k, red if r else blue), subcone,
              word | (int(r) << t))

# For each of the 16 first-sweep Boolean choices, H maps the initial
# labeling to its four signed gaps. Invertibility makes its feasible cone
# exactly the inverse image of the positive orthant, with known extreme rays.
for bits in product((False, True), repeat=4):
    A, rows, word = I, [], 0
    for t, (k, r) in enumerate(zip(order, bits)):
        red, blue, gap = forms(A, k)
        rows.append(gap if r else tuple(-v for v in gap))
        A = advance(A, k, red if r else blue)
        word |= int(r) << t
    H = Matrix(rows)
    initial_dets[int(abs(H.det()))] += 1
    inv = H.inv()
    rays = []
    for i in range(4):
        col = list(inv.col(i))
        den = lcm(*(int(z.q) for z in col))
        v = primitive(tuple(int(den*z) for z in col))
        rays.append((v, 15 ^ (1 << i)))
    visit(4, A, rays, word)

masks = tuple(sum(1 << i for i in range(40) if order[i % 4] == k)
              for k in range(4))
def quotas(w):
    return tuple((w & mask).bit_count() for mask in masks)

print("First-sweep absolute determinants:", dict(initial_dets))
print("Feasible strict words after sweeps 1..10:", [prefixes[4*s] for s in range(1,11)])
print("Prefixes with symbolic state map = identity:", dict(sorted(linear_returns.items())))
print("Per-vertex quota histogram:", dict(Counter(quotas(w) for w in words)))

def certificate(w):
    x = words[w]
    gaps, returns = replay(x)
    print("lambda =", x, "r =", quotas(w), "return sweeps =", returns)
    print("Signed gaps per sweep in vertex order (0,3,1,2):",
          [gaps[i:i+4] for i in range(0,40,4)])

for label, predicate in [
    ("total != 16", lambda w: w.bit_count() != 16),
    ("some vertex != 4", lambda w: quotas(w) != (4,4,4,4)),
]:
    bad = next((w for w in words if predicate(w)), None)
    print(label, "UNSAT" if bad is None else "SAT")
    if bad is not None:
        certificate(bad)

print("Smallest ray-sum certificate by L1 norm:")
certificate(min(words, key=lambda w: (sum(map(abs, words[w])), words[w])))
d = (1,3,2,6)
W = Matrix([[6*gcd(q,di)**2//di for di in d] for q in (1,2,3,6)])
print("6 times the unweighting matrix:", W.tolist(), "det =", W.det())
```

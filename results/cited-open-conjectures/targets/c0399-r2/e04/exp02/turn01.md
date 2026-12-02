```python
from collections import Counter
from math import prod
from random import Random
from sympy import Matrix

# Vertex 4*i+j: i=0,...,4 along A5; j=0 is the D4 center.
n, P, p = 20, 12, 1009
G, D, color = [], [], []
for k in range(n):
    i, j = divmod(k, 4)
    G.append([4*a+j for a in (i-1, i+1) if 0 <= a < 5])
    D.append([4*i+b for b in ((1, 2, 3) if j == 0 else (0,))])
    color.append((i + int(j != 0)) % 2)
batches = [[k for k in range(n) if color[k] == c] for c in (0, 1)]
order = batches[0] + batches[1]
print("Black then white, zero-based:", batches)

# Positive entries in each initial black column are the Gamma neighbors.
B = [[((i in G[j]) - (i in D[j])) * (1 if color[j] == 0 else -1)
      for j in range(n)] for i in range(n)]
I = [[int(i == j) for j in range(n)] for i in range(n)]
K = [1,1,1,1, 3,1,1,1, 2,2,2,2, 3,1,1,1, 1,1,1,1]
BK = [sum(a*b for a, b in zip(row, K)) for row in B]
assert not any(BK) and min(K) > 0
print("rank(B), K, B*K:", Matrix(B).rank(), K, BK)

# Definition 2.2, applied to all 40 rows, one mutable index at a time.
E = [r[:] for r in B + I]
def matrix_mutate(k):
    row = E[k][:]
    pos = [(j, a) for j, a in enumerate(row) if a > 0]
    neg = [(j, a) for j, a in enumerate(row) if a < 0]
    for i, r in enumerate(E):
        if i == k:
            E[i] = [-a for a in row]
            continue
        c = r[k]
        if c > 0:
            for j, a in pos:
                r[j] += c*a
        elif c < 0:
            for j, a in neg:
                r[j] -= c*a
        r[k] = -c

c_returns, c_signs = [], []
for s in range(1, P+1):
    signs = []
    for c, batch in enumerate(batches):
        for k in batch:
            col = [r[k] for r in E[n:]]
            assert any(col) and (min(col) >= 0 or max(col) <= 0)
            signs.append(1 if min(col) >= 0 else -1)
            matrix_mutate(k)
        assert E[:n] == ([[-a for a in r] for r in B] if c == 0 else B)
    c_signs.append(signs.count(1))
    if E[n:] == I:
        c_returns.append(s)
    if s in (6, 12):
        C = E[n:]
        perm = ([r.index(1) for r in C]
                if all(r in I for r in C) and len(set(map(tuple, C))) == n else None)
        print("sweep, #entries differing from I, C row-to-column permutation:",
              s, sum(a != b for r, u in zip(C, I) for a, b in zip(r, u)), perm)
print("labeled (B,C) returns:", c_returns, "positive pre-mutation columns by sweep:", c_signs)

# Independent rational Y replay. At an active vertex b_kj=-1 along
# Gamma and +1 along Delta, in BOTH batches (the black batch reverses B).
def modular_replay(y0):
    y = y0[:]
    denominator_product = 1
    returns, halfway = [], None
    for s in range(1, P+1):
        for k in order:
            a = y[k]
            b = (1+a) % p
            if not a or not b:
                return None
            denominator_product = denominator_product*a*b % p
            for j in G[k]:
                y[j] = y[j]*b % p
            ratio = a*pow(b, -1, p) % p
            for j in D[k]:
                y[j] = y[j]*ratio % p
            y[k] = pow(a, -1, p)
        if y == y0:
            returns.append(s)
        if s == 6:
            halfway = y[:]
    return denominator_product, halfway, y, returns

skipped = Counter()
for start in range(2, p-n):
    y0 = list(range(start, start+n))
    character = prod(pow(a, e, p) for a, e in zip(y0, K)) % p
    if character == 1:
        skipped["kernel character = 1"] += 1
        continue
    result = modular_replay(y0)
    if result is None:
        skipped["singular evaluation"] += 1
        continue
    print("modular y0, y0^K, discarded:", y0, character, dict(skipped))
    print("product of a*(1+a) over 240 mutations, y6, y12, labeled returns:", result)
    break
else:
    raise RuntimeError("No nonsingular off-image evaluation found")

# Independent coefficient-free (2.2); keep the signed gap at every mutation.
def tropical_replay(x0):
    x, gaps = x0[:], []
    for _ in range(P):
        for k in order:
            g = sum(x[j] for j in G[k])
            d = sum(x[j] for j in D[k])
            gaps.append(g-d)
            x[k] = max(g, d) - x[k]
    return gaps, x

rng = Random(251018031)
witness = candidate = None
for bound in (25, 1000):
    counts, ties, nonreturns = Counter(), 0, 0
    sweep_patterns = set()
    for _ in range(256):
        x0 = [rng.randint(-bound, bound) for _ in range(n)]
        gaps, final = tropical_replay(x0)
        assert len(gaps) == 240
        nonreturns += final != x0
        if 0 in gaps:
            ties += 1
            continue
        reds = sum(z > 0 for z in gaps)
        counts[reds] += 1
        sweep_patterns.add(tuple(sum(z > 0 for z in gaps[a:a+n])
                                 for a in range(0, 240, n)))
        if witness is None:
            witness = (x0, gaps, final)
        if reds != 120 and candidate is None:
            candidate = (x0, gaps, final)
    print("T bound, trials, tied, generic red histogram, distinct sweep-count patterns, nonreturns:",
          bound, 256, ties, dict(counts), len(sweep_patterns), nonreturns)

if witness is not None:
    x0, gaps, final = candidate if candidate is not None else witness
    print("candidate counterexample?", candidate is not None, "lambda:", x0)
    print("signed gaps in mutation order; each row is one sweep:")
    for a in range(0, 240, n):
        print(gaps[a:a+n])
    print("reds by sweep:", [sum(z > 0 for z in gaps[a:a+n]) for a in range(0, 240, n)])
    print("minimum absolute gap, final == initial:", min(map(abs, gaps)), final == x0)
```

```python
from functools import cache
from itertools import combinations_with_replacement
from collections import defaultdict
import numpy as np

D, M, K = 72, 18, 4

# Pack truncated polynomials into integers. For a fixed incoming state,
# each completion is determined by its frequencies, so unrestricted
# coloured partition counts bound every retained digit, even in a tail.
free = [1] + [0] * D
for i in range(1, D + 1):
    for _ in range(4 + (i % 2 == 0)):
        for j in range(i, D + 1):
            free[j] += free[j - i]
bits = max(free).bit_length()
digit = (1 << bits) - 1
mask = (1 << (bits * (D + 1))) - 1

@cache
def states(r):
    return tuple(combinations_with_replacement(range(K + 1), r))

@cache
def ids(r):
    return {s: i for i, s in enumerate(states(r))}

# Slice t has size index i=2t-j in zero-based row j.
# If h[j] is the largest path sum ending at that vertex, then
# f[j] = h[j] - max(h[j-1], old[j-1]), with missing predecessors zero.
# Within a slice h is nondecreasing; row 8 is not needed by the next slice.
@cache
def edges(t, load=None):
    bulk = load is None
    r = min(9, 2*t + 2)
    incoming = states(min(8, 2*t))
    outgoing = states(r)
    h = np.array(outgoing, dtype=np.int16)
    j = np.arange(r, dtype=np.int16)
    dest = np.array([ids(min(r, 8))[s[:8]] for s in outgoing])
    rows = []
    for old in incoming:
        left = np.zeros(r - 1, dtype=np.int16)
        left[:len(old)] = old
        f = h.copy()
        f[:, 1:] -= np.maximum(h[:, :-1], left)
        ok = (f >= 0).all(axis=1)
        if bulk:
            u = np.flatnonzero(ok)
            # Weight at any bulk t is 2t*sum(f) - sum(j*f[j]).
            rows.append(tuple(zip(dest[u].tolist(), f[u].sum(axis=1).tolist(),
                                  (f[u] @ j).tolist())))
        else:
            if t == 4:
                ok &= f[:, 8] == load                 # size 0, last row
            else:
                ok &= (f[:, 2*t] == 0) & (f[:, 2*t+1] == load)
            u = np.flatnonzero(ok)
            shifts = (f[u] @ np.maximum(2*t-j, 0)).tolist()
            rows.append(tuple(zip(dest[u].tolist(), (bits*w for w in shifts))))
    return rows

# At t=41 even row 8 has size >72. Zero continuation is admissible
# from every retained state: zero frequencies cannot increase the maximum.
bulk_edges = edges(5)
bulk_tail = [1] * len(states(8))
for t in range((D + 8)//2, 4, -1):
    shifts = [bits*w for w in range(D+1)]
    bulk_tail = [
        sum(bulk_tail[v] << shifts[w] for v, length, offset in row
            if (w := 2*t*length-offset) <= D) & mask
        for row in bulk_edges
    ]

@cache
def boundary_tail(t, loads):
    if t == 5:
        return bulk_tail
    nxt = boundary_tail(t+1, loads[1:])
    return [sum(nxt[v] << shift for v, shift in row) & mask
            for row in edges(t, loads[0])]

def array_series(p):
    # Slice zero consists only of boundary frequencies k0,k1.
    start = ids(2)[(p[0], p[0]+p[1])]
    z = boundary_tail(1, p[2:])[start]
    return tuple((z >> (bits*d)) & digit for d in range(D+1))

def product_block(p):
    lam = [sum(p[i:]) for i in range(1, 6)]
    e = [4 + (r % 2 == 0) - 5*(r == 0) for r in range(M)]
    for i in range(5):
        for j in range(i+1, 5):
            for a in (lam[i]-lam[j]+j-i, lam[i]+lam[j]+9-i-j):
                assert 0 < a < M
                e[a] -= 1
                e[M-a] -= 1
    return tuple(e)

def expand_product(e):
    a = [1] + [0]*D
    for d in range(1, D+1):
        m = e[d % M]
        for _ in range(abs(m)):
            if m > 0:
                for i in range(d, D+1):
                    a[i] += a[i-d]
            else:
                for i in range(D, d-1, -1):
                    a[i] -= a[i-d]
    return tuple(a)

def recover_euler(f):
    b, e = [0], [0]
    for m in range(1, D+1):
        b.append(m*f[m] - sum(b[j]*f[m-j] for j in range(1, m)))
        num = b[m] - sum(j*e[j] for j in range(1, m) if m % j == 0)
        q, rem = divmod(num, m)
        assert rem == 0
        e.append(q)
    return tuple(e)

def profiles(k, r):
    if r == 1:
        yield (k,)
    else:
        for i in range(k+1):
            for p in profiles(k-i, r-1):
                yield (i,) + p

ordered = list(profiles(K, 6))
reps = [p for p in ordered if p <= p[::-1]]
assert (len(ordered), len(reps), sum(p == p[::-1] for p in reps)) == (126, 66, 6)
results, groups = {}, defaultdict(list)
first_coef = first_period = None
coef_errors = period_errors = 0

for p in reps:
    f = array_series(p)
    block = product_block(p)
    assert block == product_block(p[::-1])
    rhs = expand_product(block)
    e = recover_euler(f)
    results[p] = f
    groups[block].append(p)
    for d in range(D+1):
        if f[d] != rhs[d]:
            coef_errors += 1
            item = (d, p, f[d], rhs[d])
            if first_coef is None or item < first_coef:
                first_coef = item
    for d in range(1, D-M+1):
        if e[d] != e[d+M]:
            period_errors += 1
            item = (d, p, e[d], e[d+M])
            if first_period is None or item < first_period:
                first_period = item

print("reps, ordered, distinct products:", len(reps), len(ordered), len(groups))
print("coefficient tests (including constants), errors, first (d,p,F,P):",
      len(reps)*(D+1), coef_errors, first_coef)
print("Euler period tests, errors, first (d,p,e_d,e_{d+18}):",
      len(reps)*(D-M), period_errors, first_period)
print("sum over reps at degrees 18,36,54,72:",
      [sum(f[d] for f in results.values()) for d in range(M, D+1, M)])
extremes = sorted(reps, key=lambda p: (results[p][D], p))
for p in dict.fromkeys([extremes[0], extremes[-1], (0,1,1,1,1,0), (0,3,0,0,0,1)]):
    print("profile, period-end counts, first array Euler block:",
          p, results[p][M::M], recover_euler(results[p])[1:M+1])
```

```python
from itertools import islice
from collections import Counter
from math import comb
import numpy as np

b = np.array([1, 1, -1, -1, -1])
c = np.array([-1, 1, 1, -1, -1])

def capacities(q, k, deficit, prefix=()):
    if k == 1:
        if 0 <= deficit < q:
            yield prefix + (q-1-deficit,)
        return
    for d in range(max(0, deficit-(k-1)*(q-1)), min(deficit, q-1)+1):
        yield from capacities(q, k-1, deficit-d, prefix+(q-1-d,))

# Use only the more abundant defect. Try the least-deficient aligned
# coordinate as pivot; if an opposing capacity blocks it, pivot there instead.
def construct(q, M):
    alpha, beta = M[:, :5], M[:, 5:10]
    v, w = M[:, 10], M[:, 11]
    g = np.where((v >= w)[:, None], b, c)
    P = np.where(g == 1, alpha, beta)
    N = np.where(g == 1, beta, alpha)
    X = q-1-P
    row = np.arange(len(M))
    i = X.argmin(axis=1)
    m = X[row, i]+1
    blocked = N < m[:, None]
    blocked[row, i] = False
    switch = blocked.any(axis=1)
    i = np.where(switch, blocked.argmax(axis=1), i)
    m = X[row, i]+1
    pos = np.zeros_like(P)
    neg = np.broadcast_to(m[:, None], N.shape).copy()
    pos[row, i] = q-m
    neg[row, i] = 0
    free = np.minimum(P-pos, N-neg)
    assert np.all(free >= 0)
    need = 2*(q-m)
    for k in range(5):
        take = np.minimum(need, free[:, k])
        pos[:, k] += take
        neg[:, k] += take
        need -= take
    assert np.all(need == 0)
    A = np.where(g == 1, pos, neg)
    B = np.where(g == 1, neg, pos)
    s = np.where(v >= w, m, 0)
    t = m-s
    assert np.all((0 <= A) & (A <= alpha) & (0 <= B) & (B <= beta))
    assert np.all((s <= v) & (t <= w))
    assert np.all(A.sum(1)+B.sum(1)+s+t == 5*q)
    assert np.all((A-B+s[:, None]*b+t[:, None]*c) % q == 0)
    return switch, m, np.column_stack((A, B, s, t))

q = 9
stream = capacities(q, 12, 2*q-7)
stats = Counter()
while batch := list(islice(stream, 8192)):
    switch, m, _ = construct(q, np.array(batch, dtype=np.int16))
    stats.update(zip(switch.tolist(), m.tolist()))
assert sum(stats.values()) == 704496
print("q=9 verified single-defect witnesses (switched pivot, defect count):", sorted(stats.items()))

def hard(q):
    return [q-1]*4+[0]+[q-1]*4+[5,q-1,q-1]

for q in (9, 27, 81, 243):
    M = np.array([hard(q)])
    assert M.sum() == 10*q-5
    _, m, witness = construct(q, M)
    # With no defects all five selected differences must be zero, hence even length.
    # With 0 < s+t < q-5, coordinate 5 cannot sum to zero.
    assert all((h+n) % q for h in range(1, q-5) for n in range(6))
    assert m[0] == q-5
    print("q, exact minimum s+t, witness:", q, int(m[0]), witness[0].tolist())

# Independent indexed count for the q=9 hardest example, directly by length
# convolution over coordinates, with no pivot or interval assumptions.
q = 9
M = hard(q)
totals = Counter()
for s in range(M[10]+1):
    for t in range(M[11]+1):
        poly = {s+t: comb(M[10], s)*comb(M[11], t)}
        for i in range(5):
            out = Counter()
            for a in range(M[i]+1):
                for n in range(M[i+5]+1):
                    if (a-n+s*int(b[i])+t*int(c[i])) % q:
                        continue
                    weight = comb(M[i], a)*comb(M[i+5], n)
                    for L, coeff in poly.items():
                        if L+a+n <= 5*q:
                            out[L+a+n] += coeff*weight
            poly = out
        totals[s+t] += poly.get(5*q, 0)
print("q=9 hard example: exact N45 =", sum(totals.values()),
      "; indexed witnesses at minimum defect count =", totals[4])
assert min(h for h, n in totals.items() if n) == 4
```

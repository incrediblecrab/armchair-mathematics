```python
from itertools import combinations, product
import numpy as np

def test(n, i, j):
    k, r = n-j, j-i+1
    # s_0 is the negated swap of positions 1,2; s_a swaps positions a,a+1.
    w = list(range(-1, -n-1, -1))
    for a in range(i, j+1):
        w[a-1], w[a] = w[a], w[a-1]
    desc = ([0] if w[0]+w[1] < 0 else []) + [
        a for a in range(1, n) if w[a-1] > w[a]]
    assert set(desc) == set(range(n)) - {j}

    # Strip right descents: this gives a reduced word in right-to-left action order.
    u, word = w.copy(), []
    while u != list(range(1, n+1)):
        if u[0]+u[1] < 0:
            word.append(0)
            u[0], u[1] = -u[1], -u[0]
        else:
            a = next(a for a in range(1, n) if u[a-1] > u[a])
            word.append(a)
            u[a-1], u[a] = u[a], u[a-1]
    L = len(word)
    assert L == n*(n-1)-r

    # Signed tails index cosets of D_j x S_k. Since w is coset-maximal,
    # membership of a tail in the projected subword ideal is exact for every lift.
    p = [3**a for a in range(n)]
    signs = list(product((-1, 1), repeat=k))
    code = np.array(sorted(sum(s*p[a] for a, s in zip(A, sig))
                           for A in combinations(range(n), k) for sig in signs),
                    dtype=np.int64)
    Z = ((code[:, None] + (3**n-1)//2) // np.array(p)) % 3 - 1
    ids = np.arange(len(code))
    def reflection(a, b, s):
        new = code + (s*Z[:, b]-Z[:, a])*p[a] + (s*Z[:, a]-Z[:, b])*p[b]
        return np.searchsorted(code, new)
    S = np.array([reflection(0, 1, -1)] +
                 [reflection(a-1, a, 1) for a in range(1, n)])
    e = np.searchsorted(code, sum(p[j:]))
    inside = np.zeros(len(code), dtype=bool)
    inside[e] = True
    for a in word:
        inside |= inside[S[a]]

    # Minimum lift lengths, independent of the proposed statistic P.
    dist = np.full(len(code), -1, dtype=int)
    dist[e] = 0
    front = np.array([e])
    h = 0
    while front.size:
        near = np.unique(S[:, front])
        front = near[dist[near] == -1]
        h += 1
        dist[front] = h
    assert np.all(dist >= 0)

    labels = [(a, b, s) for a, b in combinations(range(n), 2) for s in (-1, 1)]
    degree = np.zeros(len(code), dtype=int)
    for t in labels:
        # Count each literal LEFT reflection once, even when it fixes the tail.
        degree += inside[reflection(*t)]
    q = degree-L
    low = np.count_nonzero(Z[:, :i], axis=1)
    highpos = (Z[:, i:] == 1).sum(axis=1)
    b = low+highpos
    P = low+2*highpos
    repair = np.select([(b == 1) & (low == 1),
                        (b == 1) & (highpos == 1),
                        (b == 2) & (highpos == 2)], [r, r-1, 1], default=0)
    zero = inside & (q == 0)
    p_rises = zero_to_pos = 0
    for t in labels:
        dst = reflection(*t)
        up = dist[dst] > dist
        assert np.all((dst == ids) | (dist[dst] != dist))
        p_rises += int(np.count_nonzero(up & (P[dst] > P)))
        zero_to_pos += int(np.count_nonzero(up & zero & inside[dst] & (q[dst] > 0)))
    errors = (int(np.count_nonzero(inside != (b > 0))),
              int(np.count_nonzero(inside & (q != r-repair))),
              int(np.count_nonzero(zero != (P == 1))), p_rises, zero_to_pos)
    hist = {int(v): int(c) for v, c in zip(*np.unique(q[inside], return_counts=True))}
    return L, int((~inside).sum()), hist, errors

print("m n length excluded_tails defect:tail_counts "
      "errors(membership,repair,zero_class,P_up,zero_to_positive_up)", flush=True)
for m in range(2, 13):
    n = 2*m+2
    print(m, n, *test(n, m, 2*m-1), flush=True)

for n in (4, 6, 8, 10):
    cases = zeros = 0
    totals = np.zeros(5, dtype=np.int64)
    for i in range(2, n-1):
        for j in range(i+1, n):
            _, _, hist, errors = test(n, i, j)
            if any(errors):
                print("mismatch at", (n, i, j), errors, flush=True)
            cases += 1
            zeros += hist.get(0, 0)
            totals += errors
    print("all paths: n, tops, zero tails, errors:", n, cases, zeros, totals.tolist(),
          flush=True)
```

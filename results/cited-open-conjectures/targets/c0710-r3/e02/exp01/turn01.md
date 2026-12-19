```python
from math import isqrt, prod
from time import monotonic
import numpy as np

def b(m):
    h = m // 2
    return h * (3*h + (1 if m % 2 else -1)) // 2

def square_indices(N, q, a):
    return [i for i in range(N) if isqrt(a + q*i)**2 == a + q*i]

def sweep(limit=60000):
    start = monotonic()
    primes = [[] for _ in range(limit + 1)]
    for p in range(2, limit + 1):
        if not primes[p]:
            for j in range(p, limit + 1, p):
                primes[j].append(p)

    moduli = cut_only = buckets = windows = ties = max_rank = 0
    best = longest_tie = None
    for q in range(2, limit + 1):
        if q == 24:
            continue
        ps = primes[q]
        r = (4 if q % 8 == 0 else 2 if q % 4 == 0 else 1) * prod(2 for p in ps if p != 2)
        assert 8*q > 3*r*r
        K = 1
        while 8*q*K*K < 3*r*r*(K+1)**2:
            K += 1
        last_m = K*r
        moduli += 1

        if last_m < 5:
            cut_only += 1
        else:
            unit = np.ones(q, dtype=bool)
            for p in ps:
                unit[::p] = False
            roots = np.flatnonzero(unit).astype(np.int64)
            residues = roots**2 % q
            order = np.argsort(residues, kind="stable")
            R = roots[order].reshape(-1, r)
            C = residues[order].reshape(-1, r)
            assert np.array_equal(C[:, 0], C[:, -1])
            assert np.all(C[1:, 0] > C[:-1, 0])
            assert ((K+1)*q)**2 < 2**63

            # Each row starts in the first period; columns past r extend that same row.
            S = np.concatenate([R + t*q for t in range(K+1)], axis=1)**2
            buckets += R.shape[0]
            max_rank = max(max_rank, last_m)
            windows += (last_m - 4)*R.size
            for m in range(5, last_m + 1):
                D = S[:, m-1:m-1+r] - S[:, :r]
                flat = int(D.argmin())
                row, col = divmod(flat, r)
                d = int(D[row, col])
                W, rem = divmod(d, q)
                assert rem == 0
                x = int(R[row, col])
                y = isqrt(x*x + d)
                assert y*y == x*x + d
                gap = W - b(m)
                record = (gap, q, m, x, y)
                if best is None or record < best:
                    best = record
                if gap < 0:
                    N, a = b(m), x*x
                    I, J = square_indices(N, q, a), square_indices(N, 24, 1)
                    assert len(I) >= m and len(J) == m-1
                    print("HIT", dict(q=q, a=a, N=N, m=m, x=x, y=y, W=W,
                                      square_indices=I, benchmark_indices=J), flush=True)
                    return
                if gap == 0:
                    ties += int(np.count_nonzero(D == d))
                    if longest_tie is None or m > longest_tie[0]:
                        longest_tie = (m, q, x, y, W)

        elapsed = monotonic() - start
        if q % 10000 == 0 or q == limit or elapsed >= 250:
            print("NO STRICT HIT", dict(through=q, moduli=moduli, cutoff_only=cut_only,
                  enumerated_buckets=buckets, enumerated_windows=int(windows),
                  max_enumerated_rank=max_rank, enumerated_ties=ties,
                  best_gap_q_m_x_y=best, longest_tie_m_q_x_y_W=longest_tie,
                  seconds=round(elapsed, 2)), flush=True)
            if elapsed >= 250:
                return

sweep()
```

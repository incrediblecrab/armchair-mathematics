```python
from collections import Counter
from math import gcd, isqrt
import numpy as np

def benchmark_index(m):
    r = 3*m - (2 if m % 2 else 1)
    return (r*r - 1) // 24

def scan():
    starts = residues = blocks = pruned = 0
    near = [Counter(), Counter()]  # W = b_m and W = b_m + 1
    examples = [None, None]
    max_num, max_den, maximizers = 0, 1, []

    for q in range(1, 10001):
        if q == 24:
            continue  # Covered for all m by the separate argument in the log.

        x = np.arange(q, dtype=np.int64)
        x = x[np.gcd(x, q) == 1]  # Includes x = 0 for q = 1.
        z = x*x % q
        counts = np.bincount(z, minlength=q)
        rho = int(counts[1 % q])
        occupied = counts[counts != 0]
        assert rho >= 1 and np.all(occupied == rho)
        assert 15*rho*rho <= 32*q  # Squared form of the proposed cutoff bound.
        cmp = rho*rho*max_den - max_num*q
        if cmp > 0:
            max_num, max_den, maximizers = rho*rho, q, [q]
        elif cmp == 0:
            maximizers.append(q)

        # Stable sorting preserves increasing roots within each residue.
        R = x[np.argsort(z, kind="stable")].reshape(-1, rho)
        ext = np.concatenate((R, R + q), axis=1)
        first_sq = R*R
        starts += x.size
        residues += R.shape[0]
        blocks += x.size * (10*rho - 5)

        for m in range(5, 10*rho):
            b = benchmark_index(m)
            k, s = divmod(m - 1, rho)
            # The last root is at least k*q beyond the first, so W >= k²*q.
            # Retain even one-index misses, to measure how close blocks come.
            if k*k*q > b + 1:
                pruned += x.size
                continue
            last = ext[:, s:s+rho] + k*q
            span = last*last - first_sq
            if int(span.min()) < q*b:
                i, j = map(int, np.unravel_index(span.argmin(), span.shape))
                root = int(R[i, j])
                a, N = root*root, b
                indices = [n for n in range(N)
                           if isqrt(a + q*n)**2 == a + q*n]
                reference = [n for n in range(N)
                             if isqrt(1 + 24*n)**2 == 1 + 24*n]
                assert N >= 6 and len(indices) >= m and len(reference) == m-1
                print("COUNTEREXAMPLE:", dict(N=N, a=a, q=q, m=m,
                      square_indices=indices, benchmark_indices=reference))
                return

            for d in (0, 1):
                mask = span == q*(b+d)
                n = int(np.count_nonzero(mask))
                if n:
                    near[d][m] += n
                    if examples[d] is None or m > examples[d]["m"]:
                        i, j = map(int, np.unravel_index(mask.argmax(), mask.shape))
                        root = int(R[i, j])
                        roots = [int(R[i, (j+h) % rho]) + ((j+h)//rho)*q
                                 for h in range(m)]
                        indices = [(v*v - root*root)//q for v in roots]
                        assert indices[-1] == b+d
                        examples[d] = dict(m=m, q=q, a=root*root, b_m=b,
                                           indices=indices)

    g = gcd(max_num, max_den)
    print("NO STRICT WIN: all primitive moduli 1..10000, except q=24 "
          "which is covered separately in the log.")
    print("Unit square residues:", residues, "starting roots:", starts)
    print("Blocks covered:", blocks, "by period lower bound:", pruned,
          "by explicit endpoint comparison:", blocks-pruned)
    print("Maximum rho(q)^2/q:", (max_num//g, max_den//g), "at q =", maximizers)
    for d in (0, 1):
        print(f"W = b_m + {d}: counts by m =", dict(sorted(near[d].items())),
              "largest-m example =", examples[d])

scan()
```

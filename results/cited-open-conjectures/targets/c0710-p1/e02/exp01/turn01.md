```python
from math import isqrt, lcm
import numpy as np

def H(k):
    s = 3*k - 1 - k%2
    return (s*s - 1)//24

def hits(q, a, N):
    out = []
    for n in range(N):
        x = isqrt(a + q*n)
        if x*x == a + q*n:
            out.append((n, x))
    return out

def sweep():
    totals = [0]*6
    best = None
    for lo in range(1, 8193, 1024):
        counts = [0]*6
        batch_best = None
        for q in range(lo, lo+1024):
            x = np.arange(1, q+1, dtype=np.int64)
            x = x[np.gcd(x, q) == 1]
            residues = x*x % q
            order = np.argsort(residues, kind="stable")
            R = int(np.count_nonzero(residues == 1 % q))
            roots = x[order].reshape(-1, R)
            classes = residues[order].reshape(-1, R)
            assert np.all(classes == classes[:, :1])
            assert np.all(np.diff(classes[:, 0]) > 0)

            B = lcm(R, 2)
            L = B//R
            ks = np.arange(5, 5+B, dtype=np.int64)
            s = 3*ks - 1 - ks%2
            j = np.arange(R)[:, None] + ks - 1
            u = roots[:, :, None]
            v = roots[:, j%R] + q*(j//R)

            # For k=ks+tB, the endpoint is v+tqL and 24D(t)=At²+bt+c.
            A = 24*q*L*L - 9*B*B
            b = 48*L*v - 6*B*s
            c = 24*((v*v-u*u)//q) - (s*s-1)
            assert B <= 128 and int(v.max()) <= 8*q
            unbounded = (A < 0) | ((A == 0) & (b < 0))

            if np.any(unbounded):
                g, i, h = map(int, np.argwhere(unbounded)[0])
                t = 0
                while (A*t + int(b[g,i,h]))*t + int(c[g,i,h]) >= 0:
                    t = 2*t+1
            else:
                m = c
                if A > 0 and np.any(b < -A):
                    f = np.maximum(0, (-b)//(2*A))
                    left = (A*f+b)*f+c
                    right = left + A*(2*f+1)+b
                    m = np.minimum(left, right)
                if int(m.min()) < 0:
                    g, i, h = map(int, np.unravel_index(m.argmin(), m.shape))
                    linear = int(b[g,i,h])
                    f = max(0, (-linear)//(2*A)) if A else 0
                    t = min((f, f+1), key=lambda z: (A*z+linear)*z)
                else:
                    other = classes[:, 0] != 1 % q
                    counts[0] += len(roots)
                    counts[1] += x.size
                    counts[2] += m.size
                    counts[3] += int(np.count_nonzero(m == 0))
                    mo = m[other]
                    counts[4] += mo.size
                    counts[5] += int(np.count_nonzero(mo == 0))
                    if mo.size:
                        gap = int(mo.min())//24
                        if batch_best is None or gap < batch_best[0]:
                            gg, i, h = map(int, np.unravel_index(mo.argmin(), mo.shape))
                            g = int(np.flatnonzero(other)[gg])
                            linear = int(b[g,i,h])
                            f = max(0, (-linear)//(2*A)) if A else 0
                            t = min((f, f+1), key=lambda z: (A*z+linear)*z)
                            k = int(ks[h])+t*B
                            start = int(roots[g,i])
                            end = int(v[g,i,h])+t*q*L
                            assert end*end-start*start == q*(H(k)+gap)
                            batch_best = (gap, q, int(classes[g,0]), start, end, k)
                    continue

            k = int(ks[h])+t*B
            a = int(roots[g,i])**2
            N = H(k)
            actual, benchmark = hits(q, a, N), hits(24, 1, N)
            assert len(actual) >= k and len(benchmark) == k-1
            print("COUNTEREXAMPLE q,a,N,k:", q, a, N, k)
            print("candidate (index,root):", actual)
            print("benchmark (index,root):", benchmark)
            return

        totals = [a+b for a,b in zip(totals, counts)]
        best = batch_best if best is None else min(best, batch_best)
        print("exhausted", lo, lo+1023, "counts", counts,
              "closest non-1 (gap,q,residue,u,v,k)", batch_best, flush=True)

    print("TOTAL [residue groups, starts, quadratics, zero-min quadratics,"
          " non-1 quadratics, non-1 zero-min quadratics]:", totals)
    gap, q, residue, u, v, k = best
    print("Closest non-1:", best)
    for N in sorted({H(k), H(k)+1, H(k)+gap+1}):
        print("N =", N, "candidate:", hits(q, u*u, N), "benchmark:", hits(24, 1, N))

sweep()
```

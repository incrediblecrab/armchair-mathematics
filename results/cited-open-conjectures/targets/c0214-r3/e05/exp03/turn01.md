```python
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, factorial, lcm
import numpy as np

def cells(m, a, b):
    r = 2*m
    return {(i, j) for i in range(1, m+2) for j in range(i, r+2)
            if i+j in (r, r+1)
            or (i+j == r-1 and i % 2 == a)
            or (i+j == r+2 and (i % 3 == b or i == j))}

def endpoints(P):
    rows = [sorted(j for u, j in P if u == i)
            for i in range(1, max(i for i, j in P)+1)]
    lam = tuple(js[-1]-i+1 for i, js in enumerate(rows, 1))
    mu = tuple(js[0]-i for i, js in enumerate(rows, 1) if js[0] > i)
    def sd(p):
        return {(i, j) for i, n in enumerate(p, 1) for j in range(i, i+n)}
    assert all(all(x > y for x, y in zip(p, p[1:])) for p in (lam, mu))
    assert sd(mu) <= sd(lam) and sd(lam)-sd(mu) == P
    return lam, mu

def by_rows(P, k):
    old_cols, old = (), {(): 1}
    for i in range(1, max(u for u, j in P)+1):
        cols = sorted(j for u, j in P if u == i)
        overlap = [(old_cols.index(j), v) for v, j in enumerate(cols) if j in old_cols]
        old = {y: sum(n for x, n in old.items() if all(x[u] <= y[v] for u, v in overlap))
               for y in combinations_with_replacement(range(k), len(cols))}
        old_cols = cols
    return sum(old.values())

def filling_values(M, a, b, degrees):
    out = {m: [0] for m in degrees}
    for k in range(1, max(degrees.values())+2):
        v = np.arange(k, dtype=object)
        tri = v[:, None] <= v[None, :]
        end_weight = k-v
        # A[x,y]: X_i=x, Y_i=y, with labels 0,...,k-1.
        A = np.where(tri, end_weight if b == 1 else 1, 0).astype(object)
        for i in range(1, M+1):
            if i in out and k <= degrees[i]+1:
                out[i].append(int(A.sum(axis=0) @ end_weight))
            if i == M:
                break
            if (i+1) % 3 == b:
                # Kernel k-max(y,z): prefix in y, then suffix in z.
                B = A.cumsum(axis=1)[:, ::-1].cumsum(axis=1)[:, ::-1]
            else:
                B = A.sum(axis=1)[:, None]
            B = np.where(tri, B, 0)
            if i % 2 == a:
                # Kernel 1+min(x,w): suffix in x, then prefix in w.
                A = B[::-1, :].cumsum(axis=0)[::-1, :].cumsum(axis=0)
            else:
                A = B.sum(axis=0)[None, :]
            A = np.where(tri, A, 0)
    return out

def coefficients(values, d):
    scale = lcm(*range(1, d+1))
    L = Fraction(sum((-1)**(k-1)*comb(d,k)*(scale//k)*values[k]
                     for k in range(1, d+1)), scale)
    diff = values[:]
    C = []
    while diff:
        C.append(diff[0])
        diff = [y-x for x, y in zip(diff, diff[1:])]
    assert C.pop() == 0 and len(C) == d+1 and all(n > 0 for n in C[1:])
    # Horner conversion from sum C_j (t)_j / j!, scaled by d!.
    fac = factorial(d)
    p = [C[d]]
    for j in reversed(range(d)):
        p = [fac//factorial(j)*C[j]-j*p[0]] + [
            s-j*t for s, t in zip(p, p[1:])] + [p[-1]]
    assert p[0] == 0 and Fraction(p[1], fac) == L and sum(p) == fac
    return L, p, fac

M = 30
results = {}
npositive = nzero = nnegative = 0
for a in range(2):
    for b in range(3):
        shapes = {m: cells(m, a, b) for m in range(6, M+1)}
        ends = {m: endpoints(P) for m, P in shapes.items()}
        ds = {m: len(P) for m, P in shapes.items()}
        values = filling_values(M, a, b, ds)
        for k in (2, 3):
            assert values[6][k] == by_rows(shapes[6], k)
        for m, d in ds.items():
            L, p, fac = coefficients(values[m], d)
            npositive += sum(x > 0 for x in p[1:])
            nzero += sum(x == 0 for x in p[1:])
            nnegative += sum(x < 0 for x in p[1:])
            results[m,a,b] = L
            if any(x < 0 for x in p):
                j = next(j for j, x in enumerate(p) if x < 0)
                print("NEGATIVE", (m,a,b), ends[m], "degree", j,
                      Fraction(p[j], fac), "counts", values[m], flush=True)
                raise SystemExit
        print("a,b", (a,b), "m=6: d,F(2),F(3),L", ds[6], *values[6][2:4],
              results[6,a,b], "m=30: d,L", ds[M], results[M,a,b], flush=True)

print("shapes, positive/zero/negative positive-degree coefficients:",
      len(results), npositive, nzero, nnegative)
print("strict decreases at fixed phase:",
      sum(results[m+1,a,b] < L for (m,a,b), L in results.items() if m < M),
      "of", 6*(M-6))
key = min(results, key=results.get)
print("minimum L:", key, results[key], "endpoints", endpoints(cells(*key)))
```

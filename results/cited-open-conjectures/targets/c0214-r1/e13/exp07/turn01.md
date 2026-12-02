```python
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import factorial
import numpy as np

def shape(k, j):
    mu = sorted((6*i+s for i in range(k) for s in (2, 3, 6)), reverse=True)
    lam = sorted(mu + [6*k+1, 6*j+1, 6*(k-1-j)+4], reverse=True)
    bands = []
    for d in range(lam[0]):
        a = sum(x > d for x in mu)
        p = sum(x > d for x in lam) - a
        bands.append((a, p))  # content d occupies rows a,...,a+p-1 (zero based)
    assert bands[0][1] == 3 and sum(p for a, p in bands) == 12*k
    return lam, mu, bands

def counts(t, bands):
    X = {p: np.array(list(combinations_with_replacement(range(t), p)),
                     dtype=np.intp).T for p in (1, 2, 3)}
    ix = {p: tuple(X[p]+1) for p in X}
    v = np.ones(X[bands[-1][1]].shape[1], dtype=object)
    cache = {}
    for h in range(len(bands)-2, -1, -1):
        a, p = bands[h]
        b, q = bands[h+1]
        key = p, q, b-a
        if key not in cache:
            choices = []
            for i in range(b-a, b-a+q):
                # If x is the current diagonal, x_i <= y_i <= x_{i+1}
                # bounds the next diagonal; a missing bound is 0 or t-1.
                hi = ix[p][i+1] if 0 <= i+1 < p else t
                opt = [(hi, 1)]
                if 0 <= i < p:
                    opt.append((X[p][i], -1))
                choices.append(opt)
            corners = []
            for c in product(*choices):
                index = tuple(i for i, sign in c)
                sign = (-1)**sum(s < 0 for i, s in c)
                corners.append((index, sign))
            cache[key] = corners
        F = np.zeros((t+1,)*q, dtype=object)
        F[ix[q]] = v
        for axis in range(q):
            np.cumsum(F, axis=axis, out=F)
        v = np.zeros(X[p].shape[1], dtype=object)
        for index, sign in cache[key]:
            if sign == 1:
                v += F[index]
            else:
                v -= F[index]
    a, b, c = X[3]
    masks = [(a == b) & (b == c), (a < b) & (b == c),
             (a == b) & (b < c), (a < b) & (b < c)]
    out = [int(v[mask].sum()) for mask in masks]
    assert sum(out) == v.sum()
    return out

def strict_chains(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    assert out[-1] == 0 and min(out) >= 0
    return out[:-1]

def scaled_monomials(C):
    m = len(C)-1
    D = factorial(m)
    result = [0]*(m+1)
    falling = [1]
    for r, count in enumerate(C):
        f = count*(D//factorial(r))
        for d, g in enumerate(falling):
            result[d] += f*g
        falling = [u-r*v for u, v in zip([0]+falling, falling+[0])]
    assert result[0] == 0 and sum(result) == D and result[-1] == C[-1]
    return result

for k in (3, 4, 5):
    for j in range((k-1)//2+1):
        lam, mu, bands = shape(k, j)
        m = 12*k
        vals = [[0]*4] + [counts(t, bands) for t in range(1, m+2)]
        groups = [strict_chains(list(col)) for col in zip(*vals)]
        C = list(map(sum, zip(*groups)))
        A = scaled_monomials(C)
        L = [sum(Fraction((-1)**(r-1)*g[r], r) for r in range(1, m+1))
             for g in groups]
        ell = Fraction(A[1], factorial(m))
        assert ell == sum(L)
        neg = [d for d in range(1, m+1) if A[d] < 0]
        zero = [d for d in range(1, m+1) if A[d] == 0]
        print("k,j =", (k,j), "area =", m, "Omega(2) =", sum(vals[2]),
              "negative degrees =", neg, "zero positive degrees =", zero,
              "linear =", str(ell), flush=True)
        print("jump subtotals (3),(1,2),(2,1),(1,1,1):",
              " ".join(map(str, L)), "linear/sum_abs =", str(ell/sum(map(abs,L)))
              if any(L) else "undefined", flush=True)
        if neg:
            print("CERTIFICATE:", lam, mu, "strict chains =", C,
                  "negative coefficients =", [(d, str(Fraction(A[d], factorial(m))))
                                               for d in neg], flush=True)
```

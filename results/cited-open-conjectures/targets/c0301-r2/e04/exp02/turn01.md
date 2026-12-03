```python
import numpy as np
from fractions import Fraction

def reduce_terms(terms, M):
    # z = exp(pi*i/M), so z**M = -1. No floating-point evaluation.
    out = [0] * M
    for exponent, coefficient in terms:
        wraps, index = divmod(exponent, M)
        out[index] += -coefficient if wraps % 2 else coefficient
    return out

def sine_product(x, y):
    return [(x+y, 1), (x-y, -1), (-x+y, -1), (-x-y, 1)]

def tail_bounds(G, t, lengths):
    # T**L = H G**(L-1) H.T. Every terminal interval is a sum
    # of singleton columns, so singletons attain both ratio bounds.
    G = G.astype(object)
    full = np.ones(t+1, dtype=object)
    end = np.array([0]*t + [1], dtype=object)
    for L in range(2, max(lengths)+1):
        full, end = full @ G, end @ G
        if L in lengths:
            ratios = [Fraction(int(a), int(b)) for a, b in zip(full, end)]
            yield L, min(ratios), max(ratios)

boundaries = transitions = 0
for t in range(33):
    M = 2*t + 4
    intervals = [(a, h) for a in range(t+1) for h in range(a, t+1)]
    a, h = np.array(intervals).T
    b = t-h
    p = np.arange(t+1)
    H = ((a[:, None] <= p) & (p <= h[:, None])).astype(np.int64)

    # For each middle frequency u, all four paths through u must pass.
    path_max = np.maximum(a[:, None], a) + np.maximum(b[:, None], b)
    T = np.maximum(0, t+1-path_max)
    assert np.array_equal(T, H @ H.T)
    G = H.T @ H
    assert np.array_equal(G, (1+np.minimum.outer(p,p))*(t+1-np.maximum.outer(p,p)))
    D = 2*np.eye(t+1, dtype=np.int64)
    D -= np.eye(t+1, k=1, dtype=np.int64) + np.eye(t+1, k=-1, dtype=np.int64)
    assert np.array_equal(D @ G, (t+2)*np.eye(t+1, dtype=np.int64))

    for lo, hi in intervals:
        c, b0 = hi-lo, t-hi
        # Compare the interval sine sum with the two theta residues
        # calculated from lambda_1=c+b0, lambda_2=b0.
        x, y = c+1, c+2*b0+2
        lhs = (term for s in range(lo, hi+1)
               for term in sine_product(1, 2*(s+1)))
        assert reduce_terms(lhs, M) == reduce_terms(sine_product(x, y), M)

    # (2-z**2-z**(-2))*v_full = 2*v_end verifies the extreme ratio.
    extreme = [(shift+sign*2*(s+1), coeff*sign)
               for s in p.tolist() for sign in (-1, 1)
               for shift, coeff in [(0, 2), (2, -1), (-2, -1)]]
    assert reduce_terms(extreme, M) == reduce_terms([(2*(t+1), 2), (-2*(t+1), -2)], M)
    boundaries += len(intervals)
    transitions += len(intervals)**2

    if t in (2, 8, 16, 32):
        for L, low, high in tail_bounds(G, t, {4, 32}):
            if L == 4 and t == 2:
                print(f"t={t}, L={L}: exact terminal extrema {low}, {high}")
            if L == 32:
                scale = 10**15
                floor_low = (scale*low).__floor__()
                ceil_high = (scale*high).__ceil__()
                print(f"t={t}, L={L}: all tails in [{floor_low},{ceil_high}]/{scale}")
print(f"Exact identities passed: 0 <= t <= 32; {boundaries} boundaries; "
      f"{transitions} ordered one-step transitions.")
```

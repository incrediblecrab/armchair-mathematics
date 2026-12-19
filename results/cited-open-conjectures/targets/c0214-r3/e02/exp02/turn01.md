```python
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb, factorial

def test(a, w, c, q):
    s = a + c - q + 1
    lam = tuple(s + w - i for i in range(1, a + 1)) + tuple(range(c, 0, -1))
    mu = tuple(s - i for i in range(1, a + 1))
    rows = [tuple(range(i + m, i + ell))
            for i, (m, ell) in enumerate(zip(mu + (0,) * c, lam), 1)]
    assert len(set(rows[a - 1]) & set(rows[a])) == q

    # Enumerate ideals in row-major cell order, enforcing both filling inequalities.
    ideals = [0]
    above = {}
    d = 0
    for row in rows:
        left = 0
        for col in row:
            bit = 1 << d
            pred = left | above.get(col, 0)
            ideals += [I | bit for I in ideals if I & pred == pred]
            left = above[col] = bit
            d += 1
    assert d == a*w + c*(c+1)//2 and ideals[-1] == (1 << d) - 1
    # Independent ideal count, conditioning on the rectangle's bottom prefix m.
    assert len(ideals) == sum(comb(w-m+a-1, a-1) * 2**min(c, c-q+m)
                              for m in range(w+1))

    index = {I: i for i, I in enumerate(ideals)}
    edges = []
    for j in range(d):
        bit = 1 << j
        edges.append([(index[I ^ bit], i) for i, I in enumerate(ideals)
                      if I & bit and (I ^ bit) in index])

    f = [1] + [0] * (len(ideals) - 1)
    chains = [0]
    for k in range(1, d + 1):
        z = f.copy()
        # Each J <= I contributes once, by adding I\J in row-major order.
        for layer in edges:
            for lo, hi in layer:
                z[hi] += z[lo]
        f = [x-y for x, y in zip(z, f)]
        chains.append(f[-1])
    assert chains[1:3] == [1, len(ideals)-2] and chains[d] > 0

    # Direct three-value filling count, independent of the ideal transform.
    prev_cols, prev = (), {(): 1}
    for cols in rows:
        overlap = [(prev_cols.index(j), v) for v, j in enumerate(cols) if j in prev_cols]
        prev = {y: sum(n for x, n in prev.items()
                       if all(x[u] <= y[v] for u, v in overlap))
                for y in combinations_with_replacement(range(3), len(cols))}
        prev_cols = cols
    assert sum(prev.values()) == 3 + 3*chains[2] + chains[3]

    # F(t) = sum_k chains[k] binom(t,k): choose the k values actually used.
    L = sum(Fraction((-1)**(k-1) * chains[k], k) for k in range(1, d+1))
    D = factorial(d)
    coeff = [0] * (d+1)  # monomial coefficients of D*F(t)
    falling = [1]
    for k in range(1, d+1):
        falling = [x - (k-1)*y for x, y in zip([0]+falling, falling+[0])]
        scale = chains[k] * (D // factorial(k))
        for j, v in enumerate(falling):
            coeff[j] += scale*v
    assert coeff[0] == 0 and Fraction(coeff[1], D) == L and sum(coeff) == D
    neg = [(j, str(Fraction(v, D))) for j, v in enumerate(coeff) if v < 0]
    print((a,w,c,q), "d", d, "ideals", len(ideals), "L", L,
          "positive degrees", sum(v > 0 for v in coeff), flush=True)
    if neg:
        print("CERTIFICATE:", "lambda", lam, "mu", mu, "negative coefficients", neg,
              "c_1 through c_d", chains[1:], flush=True)
    return L

results = {}
for a, w, c in product((3,4), (6,8), (5,6)):
    for q in range(3, min(w,c)):
        results[a,w,c,q] = test(a,w,c,q)
p = min(results, key=results.get)
print("cases", len(results), "minimum L", results[p], "at", p)
```

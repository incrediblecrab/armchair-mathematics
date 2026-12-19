```python
from math import comb
from sympy import symbols, expand, factor

def row(m, h):
    c = [1]
    for d in range(1, h + 1):
        c.append(c[-1] * (m - d + 1) // d)
    return c

for L in [*range(1, 25), 32, 64, 128]:
    t, r = 2*L*L, 2*L
    k = t + r
    n = 2*k + 1
    layers, tails = [], []
    for i in range(r + 1):
        a = t + 2*i
        inside = row(a, i)
        outside = row(n-a, r-i)
        # With d omissions inside, a rank-k set takes k-a+d outside.
        layers.append(sum(inside[d] * outside[k-a+d]
                          for d in range(max(0, a-k), i+1)))
        tails.append(sum(inside))

    P = 2 * max(tails[i] * tails[r-i] for i in range(r+1))
    upper = 2 * max(layers)  # Maximum raw sum over all independent i,j.
    central = 2 * sum(comb(k, d)*comb(k+1, d) for d in range(L+1))
    balanced = 2 * tails[L]**2
    assert upper == central < balanced <= P
    if L in (1, 2, 3, 4, 8, 24, 32, 64, 128):
        print(f"L={L} n={n} pairs={(r+1)**2} passing_raw_filter=0",
              f"layer_argmax={[i for i,v in enumerate(layers) if v==max(layers)]}",
              f"balanced_product_optimal={balanced==P}",
              f"floor(10^6 * L * (P-upper)/P)={10**6*L*(P-upper)//P}",
              (f"exact_upper={upper} exact_P={P}" if L <= 8 else ""))

# Going from i to i+1 adds two support coordinates. Gained sets take
# both new coordinates; lost sets take neither. Canceling binomials
# gives the following numerator for (gained/lost - 1).
L, i = symbols("L i", integer=True)
t, r = 2*L**2, 2*L
D = expand((t+i)*(r-i) - (i+1)*(t+r-i))
print("All-L sign certificate:",
      "slope =", factor(D.diff(i)),
      "D(L-1) =", factor(D.subs(i, L-1)),
      "D(L) =", factor(D.subs(i, L)))
```

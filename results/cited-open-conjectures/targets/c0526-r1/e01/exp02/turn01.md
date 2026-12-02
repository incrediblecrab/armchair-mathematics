```python
from itertools import product
from math import comb
import sympy as sp

q, s = sp.symbols("q s", integer=True)
for delta in (0, 1):
    V = 2*q + delta
    E = q*(q + delta)
    cap = sp.floor(sp.expand(V**2 / 4))
    u = q + s
    print(f"delta={delta}:",
          "V^2-4E =", sp.expand(V**2 - 4*E),
          "cap-E =", sp.expand(cap - E),
          "cap-(E+1) =", sp.expand(cap - (E+1)),
          "E-u(V-u) =", sp.factor(E - u*(V-u)))

# Compare at the same vertex counts as the two fences of gamma degree two.
def omega(n, m):
    return sum(
        all(a <= b if i % 2 == 0 else a >= b
            for i, (a, b) in enumerate(zip(w, w[1:])))
        for w in product(range(1, m + 1), repeat=n)
    )

for n in (6, 7):
    counts = [omega(n, m) for m in (1, 2, 3)]
    h = [sum((-1)**i * comb(n+1, i) * counts[k-i] for i in range(k+1))
         for k in range(3)]
    gamma = []
    for k in range(3):
        gamma.append(h[k] - sum(gamma[j] * comb(n-2-2*j, k-j)
                                for j in range(k)))
    _, V, E = gamma
    a, b = V//2, (V+1)//2
    print(f"fence n={n}: Omega(1..3)={counts}, h[0..2]={h}, gamma={gamma}, "
          f"K_({a},{b}) has {a*b} edges, slack={a*b-E}")
```

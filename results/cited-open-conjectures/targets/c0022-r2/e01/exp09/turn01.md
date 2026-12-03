```python
import sympy as s

for d in range(1, 6):
    admissible = list(range(d // 2 + 1, d + 1))
    interior = [i for i in admissible if i not in (d - 1, d)]
    print(f"d={d}: admissible={admissible}, interior={interior}")

# K_{m,m}, m >= 2: the layers about x are {x}, the opposite part,
# and the rest of x's part. Rows count neighbors in each layer.
m = s.symbols("m", integer=True, positive=True)
t = s.symbols("t")
L = s.Matrix([[0, m, 0], [1, 0, m - 1], [0, m, 0]])
print("Layer characteristic polynomial:", s.factor(L.charpoly(t).as_expr()))

# The three distinct roots are m, 0, -m, so theta_1 = 0.
# From (5), c_2 v_2(t) = (t - a_1)t - b_0.
v = [s.Integer(1), t, ((t - L[1, 1]) * t - L[0, 1]) / L[2, 1]]
k = [s.factor(p.subs(t, m)) for p in v]
u = [s.factor(p.subs(t, 0) / ki) for p, ki in zip(v, k)]
scores = [s.factor(i**2 * (1 - u[1]) / (1 - u[i])) for i in (1, 2)]
print("Layer sizes:", k, "cosines:", u, "scores at 1,2:", scores)
print("Distance-2 score in trend form:", s.expand(scores[1]))
```

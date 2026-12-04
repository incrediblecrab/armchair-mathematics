```python
from fractions import Fraction as Q
from itertools import product
from math import factorial
from sympy import Matrix

def check(n):
    a = b = list(range(1, n + 1))
    indices = sorted(product(range(n), repeat=n), key=sum)
    zero = (0,) * n
    one = {zero: Q(1)}

    # Jets in Q[w_0,...,w_{n-1}]/(w_0^n,...,w_{n-1}^n).
    def mul(f, g):
        h = {}
        for u, x in f.items():
            for v, y in g.items():
                k = tuple(i+j for i, j in zip(u, v))
                if max(k) < n:
                    h[k] = h.get(k, 0) + x*y
        return {k: x for k, x in h.items() if x}

    def sub(f, g):
        h = f.copy()
        for k, x in g.items():
            h[k] = h.get(k, 0) - x
        return {k: x for k, x in h.items() if x}

    def div(f, g):
        assert g[zero] != 0
        h = {}
        tail = [(v, y) for v, y in g.items() if v != zero]
        for k in indices:
            x = f.get(k, 0)
            for v, y in tail:
                u = tuple(i-j for i, j in zip(k, v))
                if u in h:
                    x -= y*h[u]
            if x:
                h[k] = x/g[zero]
        assert mul(h, g) == f
        return h

    def entry(i, j, power):
        # Taylor coefficients of (a_i+b_j+w_i)^(-power), power = 1 or 2.
        return {tuple(k if h == i else 0 for h in range(n)):
                (-1)**k * (1 if power == 1 else k+1) *
                Q(1, a[i]+b[j])**(power+k) for k in range(n)}

    def det_jet(power):
        m = [[entry(i, j, power) for j in range(n)] for i in range(n)]
        prev = one
        profile = []
        while True:
            profile.append((len(m)**2, max(len(p) for row in m for p in row)))
            if len(m) == 1:
                return m[0][0], profile
            pivot = m[0][0]
            m = [[div(sub(mul(pivot, m[i][j]), mul(m[i][0], m[0][j])), prev)
                  for j in range(1, len(m))] for i in range(1, len(m))]
            prev = pivot

    numerator, num_profile = det_jet(2)
    denominator, den_profile = det_jet(1)
    tensor = div(numerator, denominator)

    # Invert the row systems and contract one tensor axis at a time.
    for i in range(n):
        A = Matrix([[(-1)**k * Q(1, a[i]+b[j])**(k+1)
                     for j in range(n)] for k in range(n)])
        B = A.inv()
        assert B*A == Matrix.eye(n)
        L = [[Q(int(q.p), int(q.q)) for q in B.row(j)] for j in range(n)]
        tensor = {v: sum(L[v[i]][k]*tensor.get(v[:i]+(k,)+v[i+1:], 0)
                         for k in range(n)) for v in indices}

    for columns, c in tensor.items():
        assert c == int(len(set(columns)) == n), (columns, c)
    assert sum(c != 0 for c in tensor.values()) == factorial(n)
    print(f"n={n}: all {n**n} symbolic row-monomial coefficients agree; "
          f"{factorial(n)} ones. Bareiss (bordered minors, max jet entries/minor): "
          f"numerator={num_profile}, denominator={den_profile}")

for n in (3, 4):
    check(n)
```

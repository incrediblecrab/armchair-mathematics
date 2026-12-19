```python
from math import comb, factorial, prod

def core_table(k, T):
    cells = [(r, c) for r in range(k) for c in range(r, k)]
    bit = {z: 1 << i for i, z in enumerate(cells)}
    ideals = [0]
    for r, c in cells:
        pred = bit.get((r-1, c), 0) | bit.get((r, c-1), 0)
        ideals += [I | bit[r, c] for I in ideals if I & pred == pred]
    assert len(ideals) == 1 << k
    down = [[j for j, J in enumerate(ideals) if I & J == J] for I in ideals]
    up = [[j for j, J in enumerate(ideals) if I & J == I] for I in ideals]
    full = (1 << len(cells)) - 1
    F = [[int(I == 0) for I in ideals]]
    G = [[int(I == full) for I in ideals]]
    for s in range(T):
        F.append([sum(F[-1][j] for j in js) for js in down])
        G.append([sum(G[-1][j] for j in js) for js in up])
    allowed = [i for i, I in enumerate(ideals) if not I & bit[0, k-1]]
    return [[sum(F[x-1][i] * G[t-x+1][i] for i in allowed)
             for x in range(1, t+1)] for t in range(1, T+1)]

def interpolate_at_one(values):
    w = []
    d = values
    for j in range(len(values)):
        v, rem = divmod(d[0], factorial(j))
        assert not rem
        w.append(v)
        d = [y-x for x, y in zip(d, d[1:])]
    p = [w.pop()]
    while w:
        j = len(w)
        p = [x-j*y for x, y in zip([0]+p, p+[0])]
        p[0] += w.pop()
    return p

for k in range(4, 9):
    m = k*(k+1)//2
    table = core_table(k, m+1)

    def quotient(a):
        # Q(a,t) = (a+m)! Omega_a(t) / (t(t+1)...(t+a-1)).
        # At t=1,...,m+1, the multiplier equals
        # (t-1)! times (a+t)...(a+m), a polynomial of degree m+1-t.
        # Each summand in Omega_a(t) has a-degree <= t-1. Thus Q has
        # a-degree <= m at these nodes, hence in every t-coefficient
        # by interpolation (the t-degree is <= m by reciprocity).
        q = []
        for t, row in enumerate(table, 1):
            omega = sum(comb(a+t-x-1, t-x)*v for x, v in enumerate(row, 1))
            q.append(factorial(t-1)*prod(range(a+t, a+m+1))*omega)
        return interpolate_at_one(q)

    # Q(a,t) = sum_{h,d} B[h,d] binom(a-2,h) t^d.
    # B >= 0 would certify positivity for arbitrarily long integer arms.
    d = [quotient(a) for a in range(2, m+3)]
    B = []
    while d:
        B.append(d[0])
        d = [[v-u for u, v in zip(X, Y)] for X, Y in zip(d, d[1:])]
    for a in (m+3, 64):
        assert quotient(a) == [sum(comb(a-2, h)*row[j] for h, row in enumerate(B))
                               for j in range(m+1)]
    bad = [(h, j, v) for h, row in enumerate(B)
           for j, v in enumerate(row) if v < 0]
    zero = sum(v == 0 for row in B for v in row)
    print("k", k, "basis entries (negative, zero, positive):",
          (len(bad), zero, (m+1)**2-len(bad)-zero),
          "first negative:", bad[:1],
          "all coefficients at a=2 strictly positive:", min(B[0]) > 0)
```

```python
from math import comb, factorial, prod
from fractions import Fraction

def core_counts(k, T):
    cells = [(r, c) for r in range(k) for c in range(r, k)]
    bit = {cell: 1 << i for i, cell in enumerate(cells)}
    ideals = []
    for s in range(1 << k):
        lengths = [h for h in range(k, 0, -1) if s & (1 << (h - 1))]
        ideals.append(sum(bit[r, c] for r, h in enumerate(lengths)
                          for c in range(r, r + h)))
    down = [[j for j, J in enumerate(ideals) if J & I == J] for I in ideals]
    up = [[j for j, J in enumerate(ideals) if J & I == I] for I in ideals]
    full = (1 << len(cells)) - 1
    F = [[int(I == 0) for I in ideals]]
    G = [[int(I == full) for I in ideals]]
    # F[s][I] counts fillings of I; G[s][I] counts fillings of C\I.
    for t in range(1, T + 1):
        f, g = F[-1], G[-1]
        F.append([sum(f[j] for j in js) for js in down])
        G.append([sum(g[j] for j in js) for js in up])
        assert (F[t][-1] * prod(r+c+1 for r, c in cells)
                == prod(t+r+c for r, c in cells))
        assert F[t][-1] == G[t][0]
    allowed = [i for i, I in enumerate(ideals) if not I & bit[0, k-1]]
    return [None] + [
        [sum(F[x-1][i] * G[t-x+1][i] for i in allowed)
         for x in range(1, t+1)] for t in range(1, T+1)
    ]

def mul_linear(p, b):
    return [x + b*y for x, y in zip([0]+p, p+[0])]

def evaluate(p, x):
    v = 0
    for b in reversed(p):
        v = x*v + b
    return v

def recover(k, a, inner):
    m = k*(k+1)//2
    n = m + a
    den = factorial(n)
    T = m + 2
    vals = [0] + [sum(comb(t-x+a-1, a-1)*v for x, v in enumerate(inner[t], 1))
                  for t in range(1, T+1)]
    assert vals[1] == 1 and vals[2] == (2*a+1)*(1 << (k-1))

    # Q = n! Omega / rising(t,a) is integral: n! Omega is integral
    # and reciprocity gives the monic divisor rising(t,a).
    qvals = []
    for t in range(1, T+1):
        v, rem = divmod(den * vals[t], prod(range(t, t+a)))
        assert rem == 0
        qvals.append(v)
    # Extrapolate Q(0) first, to isolate the linear term of Omega.
    q0 = sum((-1)**j * comb(m+1, j+1) * qvals[j] for j in range(m+1))
    lin = Fraction(q0 * factorial(a-1), den)

    d = qvals[:-1]
    newton = []
    for s in range(m+1):
        v, rem = divmod(d[0], factorial(s))
        assert rem == 0
        newton.append(v)
        d = [y-x for x, y in zip(d, d[1:])]
    p = [newton[-1]]
    for s in range(m-1, -1, -1):
        p = mul_linear(p, -(s+1))
        p[0] += newton[s]
    assert p[0] == q0 and evaluate(p, T) == qvals[-1]
    for b in range(a):
        p = mul_linear(p, b)
    assert p[0] == 0 and p[-1] > 0 and sum(p) == den
    assert Fraction(p[1], den) == lin
    return lin, p, vals

total_pos = total_zero = total_neg = 0
witness = None
for k in range(4, 9):
    m = k*(k+1)//2
    inner = core_counts(k, m+2)
    linear = []
    neg_shapes = 0
    for a in range(2, 65):
        lin, p, vals = recover(k, a, inner)
        linear.append(lin)
        total_pos += sum(v > 0 for v in p[1:])
        total_zero += sum(v == 0 for v in p[1:])
        total_neg += sum(v < 0 for v in p[1:])
        bad = [i for i, v in enumerate(p) if v < 0]
        if bad:
            neg_shapes += 1
            key = (m+a, k, a, bad[0])
            if witness is None or key < witness[0]:
                witness = (key, Fraction(p[bad[0]], factorial(m+a)), vals[1:-1])
        if (k, a) == (4, 2):
            print("smallest shape: counts at t=1,...,m+1:", vals[1:-1])
            print("smallest shape: n! Omega coefficients, ascending:", p)
    print("k =", k, "negative shapes =", neg_shapes,
          "linear at a=2,64:", str(linear[0]), str(linear[-1]),
          "strict decreases out of 62:", sum(x > y for x, y in zip(linear, linear[1:])),
          "min linear:", str(min(linear)), "at a =", linear.index(min(linear))+2)
print("positive-degree coefficients (positive, zero, negative):", total_pos, total_zero, total_neg)
print("smallest negative certificate ((n,k,a,degree), coefficient, counts t=1,...,m+1):", witness)
```

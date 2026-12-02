```python
from itertools import combinations
from math import factorial, prod

def moments(nmax, t):
    return [prod(h + (n + 1 - h)*t for h in range(1, n + 1))
            for n in range(nmax + 1)]

def exact_div(x, y):
    q, rem = divmod(x, y)
    assert rem == 0
    return q

def replacement_data(c, r, E):
    # Fraction-free elimination on [B | U], then solve B Y = det(B) U.
    cols = (*range(r), *E)
    A = [[c[i+j] for j in cols] for i in range(r)]
    prev = 1
    for k in range(r - 1):
        pivot = A[k][k]
        assert pivot != 0
        for i in range(k + 1, r):
            v = A[i][k]
            for j in range(k + 1, r + 3):
                A[i][j] = exact_div(pivot*A[i][j] - v*A[k][j], prev)
            A[i][k] = 0
        prev = pivot
    d = A[-1][r-1]
    assert d != 0
    Y = [[0]*3 for _ in range(r)]
    for i in reversed(range(r)):
        for j in range(3):
            Y[i][j] = exact_div(d*A[i][r+j] -
                                sum(A[i][k]*Y[k][j] for k in range(i+1, r)),
                                A[i][i])
    return d, Y

def det3(u, v, w):
    a, b, c = u
    d, e, f = v
    g, h, i = w
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

def interpolate(values, start=0):
    # Newton forward differences, then expand in ordinary powers of t.
    delta = values[:]
    newton = []
    for k in range(len(values)):
        newton.append(exact_div(delta[0], factorial(k)))
        delta = [y-x for x, y in zip(delta, delta[1:])]
    p = [newton[-1]]
    for k in reversed(range(len(newton)-1)):
        s = start + k
        p = ([newton[k] - s*p[0]] +
             [p[j-1] - s*p[j] for j in range(1, len(p))] + [p[-1]])
    return p

def evaluate(p, t):
    y = 0
    for v in reversed(p):
        y = y*t + v
    return y

for r in (9, 12):
    I = tuple(range(r))
    E = (r+1, r+4, r+9)
    triples = list(combinations(range(1, r-1), 3))
    cols = {H: tuple(j for j in I if j not in H) + E for H in triples}
    signs = {H: (-1)**(sum(r-1-h for h in H)-3) for H in triples}
    values = {H: [] for H in triples}
    for t in range(177):
        c = moments(I[-1]+E[-1], t)
        d, Y = replacement_data(c, r, E)
        for H in triples:
            u, v, w = H
            values[H].append(signs[H]*exact_div(det3(Y[u], Y[v], Y[w]), d*d))

    degrees, minima = [], []
    pos = zero = neg = increasing = 0
    for H in triples:
        J = cols[H]
        D = sum(I) + sum(J)
        degrees.append(D)
        p = interpolate(values[H][:D+1])
        endpoint = prod(factorial(j) for j in J)*prod(v-u for u, v in combinations(J, 2))
        assert p[0] == endpoint and p == p[::-1]
        assert all(evaluate(p, t) == y for t, y in enumerate(values[H]))
        pos += sum(x > 0 for x in p)
        zero += p.count(0)
        neg += sum(x < 0 for x in p)
        increasing += all(p[k-1] < p[k] for k in range(1, D//2+1))
        minima.append((min(p), H, p.index(min(p))))
        if H == triples[0]:
            print("sample:", "r", r, "H", H, "J", J, "D", D,
                  "c0", p[0], "k", D//2, "c_k", p[D//2], flush=True)
        if min(p) < 0:
            from sympy import Matrix
            direct = []
            for t in range(1, D+2):
                c = moments(I[-1]+J[-1], t)
                direct.append(int(Matrix([[c[i+j] for j in J] for i in I]).det(method="bareiss")))
            q = interpolate(direct, start=1)
            assert q == p
            print("CONFIRMED:", "I", I, "J", J, "D", D,
                  "negative (k, [a^(D-k)b^k])", [(k, x) for k, x in enumerate(q) if x < 0],
                  flush=True)
    print("r", r, "minors", len(triples), "degree range", (min(degrees), max(degrees)),
          "coefficients (+,0,-)", (pos, zero, neg), "strict rises to midpoint", increasing,
          "minimum (value,H,k)", min(minima), flush=True)
```

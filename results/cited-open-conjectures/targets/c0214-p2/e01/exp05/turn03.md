```python
from math import comb, lcm

def make_shapes(m, b):
    lam = list(range(b + 2*m, b - 1, -2)) + [1]
    mu = [a - 3 for a in lam[:m]] + [0, 0]
    P = [(i, j) for i in range(len(lam))
         for j in range(i + mu[i], i + lam[i])]
    i, j = P[-1]
    O = P[:-1] + [(i, j-1)]  # Move the singleton under the first long-row cell.
    return P, O, P[:-1]

def ideal_data(cells):
    ideals = [0]
    edges = []
    for k, (i, j) in enumerate(cells):
        pred = sum(1 << a for a, (r, c) in enumerate(cells[:k])
                   if (r == i and c < j) or (c == j and r < i))
        bit = 1 << k
        ideals += [v | bit for v in ideals if v & pred == pred]
    ids = set(ideals)
    for k in range(len(cells)):
        bit = 1 << k
        edges.extend((v ^ bit, v) for v in ideals if v & bit and v ^ bit in ids)
    return ideals, edges

def zeta(v, edges):
    # In row-major bit order there is one path from each ideal to each larger ideal.
    for a, b in edges:
        v[b] += v[a]

def ordinary(cells, layer):
    rows = {}
    for k, (i, j) in enumerate(cells):
        if layer & (1 << k):
            rows.setdefault(i, []).append(j)
    last = None
    for i, js in rows.items():
        assert js == list(range(js[0], js[-1]+1))
        if last is not None:
            r, left, right = last
            if left < js[0] or right < js[-1] or (i > r+1 and left <= js[-1]):
                return False
        last = i, js[0], js[-1]
    return True

def check(m, b):
    P, O, Q = make_shapes(m, b)
    n = len(P)
    x = 1 << P.index((m, m))
    z = 1 << (n-1)
    ip, ep = ideal_data(P)
    io, eo = ideal_data(O)
    iq, eq = ideal_data(Q)
    assert set(ip) <= set(io)
    D = lcm(*range(1, n+1))
    # D times the Lagrange weights for [t] at the nodes 1,...,n (f(0)=0).
    w = [0] + [(-1)**(t-1)*comb(n, t)*(D//t) for t in range(1, n+1)]
    total = exceptional = zero_linear = 0
    for J in ip:
        layers = [I for I in ip if I != J and I & J == J]
        exc = [I for I in layers if (I ^ J) & x and (I ^ J) & z]
        for I in layers:
            L = I ^ J
            if L & x and L & z:
                assert not ordinary(P, L)
                assert ordinary(O, L) and ordinary(Q, L ^ z)
            else:
                assert ordinary(P, L)
        p = dict.fromkeys(ip, 0)
        p[J] = 1
        if exc:
            o, q = dict.fromkeys(io, 0), dict.fromkeys(iq, 0)
            o[J] = q[J] = 1
        lin = dict.fromkeys(layers, 0)
        for t in range(1, n+1):
            zeta(p, ep)
            if exc:
                zeta(o, eo)
                zeta(q, eq)
                for I in exc:
                    assert p[I] == 2*o[I] - t*q[I ^ z], (m, b, I, J, t)
            for I in layers:
                lin[I] += w[t]*p[I]
        assert all(v >= 0 for v in lin.values())
        total += len(layers)
        exceptional += len(exc)
        zero_linear += sum(v == 0 for v in lin.values())
    print((m, b), "nonempty ideal intervals:", total,
          "nonordinary:", exceptional, "zero linear coefficients:", zero_linear,
          "negative:", 0, flush=True)

for m, b in [(1,4), (2,4), (2,5), (3,4)]:
    check(m, b)
```

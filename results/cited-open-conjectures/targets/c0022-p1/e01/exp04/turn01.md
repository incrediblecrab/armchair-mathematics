```python
from collections import Counter, deque
from math import comb
import sympy as sp

def johnson_row(n, m, h, r):
    # h = m - |R intersect Y|. Replace r elements of Y to obtain Z.
    row = [0] * (m + 1)
    adds = [(q, comb(h, q) * comb(n-m-h, r-q))
            for q in range(max(0, r-(n-m-h)), min(r, h)+1)]
    for p in range(max(0, r-h), min(r, m-h)+1):
        ways = comb(m-h, p) * comb(h, r-p)
        for q, w in adds:
            row[h+p-q] += ways * w
    return row

def test(n, m, s):
    L = m + 1
    same = [johnson_row(n, m, h, s) for h in range(L)]
    cross = [johnson_row(n, m, h, m) for h in range(L)]
    Q = [same[h] + cross[h] for h in range(L)]
    Q += [cross[h] + same[h] for h in range(L)]
    k = comb(m, s)*comb(n-m, s) + comb(n-m, m)
    assert all(sum(row) == k for row in Q)

    dist = [-1] * (2*L)
    dist[0] = 0
    queue = deque([0])
    while queue:
        v = queue.popleft()
        for w, count in enumerate(Q[v]):
            if count and dist[w] == -1:
                dist[w] = dist[v] + 1
                queue.append(w)
    assert min(dist) == 0
    d = max(dist)
    profile = []
    for v, row in enumerate(Q):
        counts = [0, 0, 0]
        for w, count in enumerate(row):
            if count:
                j = dist[w] - dist[v] + 1
                assert 0 <= j <= 2
                counts[j] += count
        profile.append(tuple(counts))  # (c_i, a_i, b_i), both signs included

    if s >= 2:
        t = n - 2*m
        witness = []
        for ell in (1, 2):
            v = L + m - ell  # opposite sign, |R intersect Y| = ell
            expected = 2 * comb(m-ell, m-s) * comb(t+ell, s)
            assert dist[v] == 2 and profile[v][0] == expected
            witness.append(expected)
        assert witness[0] > witness[1]
        if (n, m) == (18, 6):
            print("a=3: diameter, two c_2 counts:", d, witness)

    layers = [{profile[v] for v in range(2*L) if dist[v] == i}
              for i in range(d+1)]
    if (n, m) == (9, 3):
        print("(9,3,1): diameter, shell-1 profiles:", d, sorted(layers[1]))
    if any(len(layer) != 1 for layer in layers):
        return d, False

    P = sp.zeros(d+1)
    for i, layer in enumerate(layers):
        c, a, b = next(iter(layer))
        P[i, i] = a
        if i:
            P[i, i-1] = c
        if i < d:
            P[i, i+1] = b
    roots = P.charpoly().as_poly().all_roots()
    theta = roots[-2]
    u = (P - theta*sp.eye(d+1)).nullspace()[0]
    u = u / u[0]
    assert u[1] == theta / k
    ratios = [sp.factor(i*i*(1-u[1])/(1-u[i])) for i in range(1, d+1)]
    print("DR (n,m,s), shell matrix, increasing eigenvalues, u, ratios:",
          (n,m,s), P.tolist(), roots, list(u), ratios)
    return d, True

summary = Counter()
for m in range(1, 65):
    for n in sp.divisors(2*m*m):
        if n > 2*m:
            s = m - 2*m*m//n
            d, dr = test(n, m, s)
            summary[d, dr] += 1
print("m <= 64: total and counts by (diameter, DR):",
      sum(summary.values()), sorted(summary.items()))

# For all s >= 2, the computed formula gives
# c_2(ell=2)/c_2(ell=1) = (s-1)(t+2) / ((m-1)(t+2-s)).
M, S = sp.symbols("m s", positive=True)
T = 2*M*S/(M-S)
gap = sp.factor((M-1)*(T+2-S) - (S-1)*(T+2))
print("all-parameter ratio denominator minus numerator:", gap)
print("s=1 division:", sp.div(2*M**2, M-1, M))
```

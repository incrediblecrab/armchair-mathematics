```python
from itertools import combinations, permutations
from fractions import Fraction
from functools import reduce
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog

def primitive(values):
    q = [Fraction(float(t)).limit_denominator(10**6) for t in values]
    d = lcm(*(v.denominator for v in q))
    a = [int(d*v) for v in q]
    g = reduce(gcd, a, 0)
    assert g > 0
    return np.array([v//g for v in a], dtype=object)

def strong(A):
    B = A + np.eye(len(A), dtype=int)
    return np.all(np.linalg.matrix_power(B, len(A)-1) > 0)

def certify(n, edges, A):
    m = len(edges)
    second = (A @ A > 0) & (A == 0)
    np.fill_diagonal(second, False)
    M = A - second.astype(int)
    T = np.zeros((n, m), dtype=int)
    D = T.copy()
    for k, (i, j) in enumerate(edges):
        T[i,k] = D[i,k] = 1
        D[j,k] = -1
    G = M.T @ T
    res = linprog(np.zeros(m), A_ub=G, b_ub=np.zeros(n),
                  A_eq=np.vstack((D, np.ones(m, dtype=int))),
                  b_eq=[0]*n+[1], bounds=(0, None), method="highs")
    if res.success:
        f = primitive(res.x)
        y = T @ f
        assert min(f) >= 0 and sum(f) > 0 and np.all(D @ f == 0)
        assert np.all(M.T @ y <= 0) and sum(y) == sum(f)
        return "flow", list(f)
    assert res.status == 2, res.message
    # z >= 0 and (Mz)_i + p_i - p_j >= 1 on every arc i -> j.
    K = np.hstack((G.T, D.T))
    sep = linprog(np.zeros(2*n), A_ub=-K, b_ub=-np.ones(m),
                  bounds=[(0,None)]*n+[(None,None)]*n, method="highs")
    assert sep.success, sep.message
    zp = primitive(sep.x)
    z, p = zp[:n], zp[n:]
    assert min(z) >= 0
    costs = M @ z
    assert all(costs[i] + p[i] - p[j] >= 1 for i,j in edges)
    return "obstruction", (edges, list(z), list(p), list(costs))

print("Code: ternary digits from least significant in lexicographic unordered-pair order;"
      " 0 absent, 1 increasing arc, 2 decreasing arc. Flows use the same pair order, skipping absent arcs.")
for n, expected in [(2,(0,0)), (3,(1,2)), (4,(4,66)), (5,(76,7998))]:
    pairs = list(combinations(range(n), 2))
    wt = {pair: 3**k for k,pair in enumerate(pairs)}
    seen, flows, obs = set(), [], []
    for code in range(3**len(pairs)):
        if code in seen:
            continue
        edges = []
        A = np.zeros((n,n), dtype=int)
        for i,j in pairs:
            digit = code // wt[i,j] % 3
            if digit:
                u,v = (i,j) if digit == 1 else (j,i)
                edges.append((u,v))
                A[u,v] = 1
        if not strong(A):
            continue
        orbit = set()
        for p in permutations(range(n)):
            orbit.add(sum(wt[p[i],p[j]] if p[i]<p[j] else 2*wt[p[j],p[i]]
                          for i,j in edges))
        assert min(orbit) == code and seen.isdisjoint(orbit)
        seen.update(orbit)
        kind, data = certify(n, edges, A)
        (flows if kind == "flow" else obs).append((code,data))
    assert (len(flows)+len(obs), len(seen)) == expected
    print(f"n={n}: {len(seen)} labeled; {len(flows)} flow classes; {len(obs)} obstructed classes")
    if obs:
        for code, (edges,z,p,costs) in obs:
            print("obstruction", code, "arcs", edges, "z", z, "p", p, "Mz", costs)
    else:
        print(" ".join(f"{code}:" + ",".join(map(str,f)) for code,f in flows))
```

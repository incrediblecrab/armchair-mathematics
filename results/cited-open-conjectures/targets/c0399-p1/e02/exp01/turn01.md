```python
import numpy as np
import sympy as sp
from math import gcd, lcm
from fractions import Fraction
from random import Random
from itertools import product, groupby

def adj(n, edges):
    A = np.zeros((n, n), dtype=object)
    for i, j, a, b in edges:
        A[i, j], A[j, i] = a, b
    return A

def simple(n, edges):
    return adj(n, [(i, j, 1, 1) for i, j in edges])

def grid(A, F):
    return (np.kron(A, np.eye(len(F), dtype=object)),
            np.kron(np.eye(len(A), dtype=object), F))

def fold(A, orbits):
    rows = [[sum(A[i, J[0]] for i in I) for J in orbits] for I in orbits]
    assert all(sum(A[i, j] for i in I) == rows[r][s]
               for r, I in enumerate(orbits) for s, J in enumerate(orbits) for j in J)
    return np.array(rows, dtype=object)

def mutate_B(B, k):
    col, row = B[:, k], B[k, :]
    M = (B + np.outer(np.maximum(col, 0), np.maximum(row, 0))
           - np.outer(np.maximum(-col, 0), np.maximum(-row, 0)))
    M[k, :], M[:, k] = -row, -col
    return M

def test(name, G, F, h, h1):
    n, P = len(G), h + h1
    assert np.array_equal(G @ F, F @ G) and not (G * F).any()
    A = G + F
    side, ds, queue = {0: 0}, {0: Fraction(1)}, [0]
    for i in queue:
        for j in range(n):
            if A[i,j]:
                dj = ds[i] * Fraction(int(A[i,j]), int(A[j,i]))
                if j not in side:
                    side[j], ds[j] = 1-side[i], dj
                    queue.append(j)
                assert side[j] != side[i] and ds[j] == dj
    d = [int(ds[j] * lcm(*(x.denominator for x in ds.values()))) for j in range(n)]
    d = np.array([a // gcd(*d) for a in d], dtype=object)
    blocks = [[i for i in range(n) if side[i] == b] for b in (0,1)]
    H = (G-F).T
    B0 = (G-F) * np.array([1-2*side[j] for j in range(n)], dtype=object)
    I = np.eye(n, dtype=object)

    # Min is the ordinary principal-coefficient convention. Returning (B,C)=(B0,I)
    # tests the tropical-seed periodicity criterion, without restricting to im(B0^T).
    # Max tracks the independent log-Y forms in the all-positive initial orthant.
    for convention in ("min", "max"):
        C, B, phases = I.copy(), B0.copy(), []
        for t in range(2*P):
            signs = set()
            for k in blocks[t%2]:
                c = C[:, k].copy()
                assert gcd(*c) == 1 and gcd(*(d*c)) == d[k]
                sg = 1 if (c >= 0).all() else -1
                assert (sg*c >= 0).all()
                signs.add(sg)
                branch = sg if convention == "min" else -sg
                C += np.outer(c, np.maximum(branch*B[k,:], 0))
                C[:, k] = -c
                B = mutate_B(B,k)
            assert np.array_equal(B, (-1)**(t+1)*B0)
            assert len(signs) == 1
            phases.append(signs.pop())
            if t+1 == P:
                assert (C >= 0).all() and (C.sum(0)==1).all() and (C.sum(1)==1).all()
                half = tuple(C[:,j].tolist().index(1) for j in range(n))
                assert all(half[half[j]] == j for j in range(n))
        runs = [(s, len(list(gr))) for s,gr in groupby(phases)]
        hp, hm = (h1,h) if convention == "min" else (h,h1)
        assert phases == ([1]*hp+[-1]*hm)*2
        assert np.array_equal(C,I) and np.array_equal(B,B0)
        print(name, convention, "runs", runs, "half-permutation", half, "full return: I")

    # Independent check of which endpoint of L(Y/(1+Y)) counts red:
    # compare the cluster log-Y update to the two sums in (2.2), mutation by mutation.
    rng = Random(260118)
    for attempt in range(100):
        x0 = np.array([rng.randint(-100000,100000) for _ in range(n)], dtype=object)
        x, B = x0.copy(), B0.copy()
        u = B.T @ x
        gaps, bylevel, first = [], {int(a):0 for a in d}, None
        for t in range(2*P):
            for k in blocks[t%2]:
                r, b = G[:,k] @ x, F[:,k] @ x
                q = u[k]
                assert q == r-b
                gaps.append(q)
                bylevel[d[k]] += int(q > 0)
                x[k] = max(r,b)-x[k]
                u += q*np.maximum((-1 if q > 0 else 1)*B[k,:], 0)
                u[k] = -q
                B = mutate_B(B,k)
                assert np.array_equal(u, B.T @ x)
            if t%2 and first is None and np.array_equal(x,x0):
                first = (t+1)//2
        if 0 not in gaps:
            assert np.array_equal(x,x0)
            print(name, "rank(B)/n", sp.Matrix(B0.tolist()).rank(), n,
                  "black/white", tuple(map(len,blocks)), "d", tuple(d))
            print("  lambda", tuple(x0), "min abs gap", min(map(abs,gaps)),
                  "first return (rounds)", first, "red by d", bylevel,
                  "total", sum(bylevel.values()), "prediction", h*n)
            break
    else:
        raise AssertionError("no generic T replay")

def path(n):
    return simple(n, [(i,i+1) for i in range(n-1)])

test("A2 x A4 (odd/odd)", *grid(path(2),path(4)), 3, 5)
test("rank-5 three levels",
     adj(5,[(0,1,1,1),(1,2,2,1),(3,4,3,1)]),
     adj(5,[(0,4,1,1),(1,3,1,3),(2,4,1,2)]), 6, 6)
test("rank-9 mixed",
     simple(9,[(0,1),(1,2),(2,3),(3,4),(5,6),(5,7),(5,8)]),
     simple(9,[(0,6),(6,4),(1,5),(5,3),(7,2),(2,8)]), 6, 4)
D6 = simple(6,[(0,1),(1,2),(2,3),(3,4),(3,5)])
G,F = grid(D6,path(5))
mate = [5*(i if i<4 else 9-i)+(4-j) for i,j in product(range(6),range(5))]
orbits = [sorted({i,mate[i]}) for i in range(30) if i<=mate[i]]
test("D6 x A5 diagonal fold", fold(G,orbits),fold(F,orbits), 10, 6)
```

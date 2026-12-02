```python
import numpy as np
import sympy as sp
from collections import Counter, deque
from fractions import Fraction
from math import gcd, lcm

def adj(n, edges):
    A = np.zeros((n, n), dtype=object)
    for i, j in edges:
        A[i, j] = A[j, i] = 1
    return A

def path(n):
    return adj(n, [(i, i+1) for i in range(n-1)])

def product(A, D):
    return np.kron(A, np.eye(len(D), dtype=object)), np.kron(np.eye(len(A), dtype=object), D)

def fold(A, orbits):
    out = []
    for I in orbits:
        row = []
        for J in orbits:
            sums = {sum(A[i, j] for i in I) for j in J}
            assert len(sums) == 1
            row.append(sums.pop())
        out.append(row)
    return np.array(out, dtype=object)

def audit(name, G, D, h, hp):
    n = len(G)
    assert np.array_equal(G @ D, D @ G) and not (G*D).any()
    A = G + D
    color = {0: 0}
    sym = {0: Fraction(1)}
    q = deque([0])
    while q:
        i = q.popleft()
        for j in range(n):
            if A[i, j]:
                v = sym[i] * Fraction(int(A[i, j]), int(A[j, i]))
                if j not in color:
                    color[j], sym[j] = 1-color[i], v
                    q.append(j)
                assert color[j] != color[i] and sym[j] == v
    assert len(color) == n
    den = lcm(*(x.denominator for x in sym.values()))
    ds = [int(sym[i]*den) for i in range(n)]
    div = gcd(*ds)
    ds = [x//div for x in ds]

    # Positive exchange column = Gamma monomial at black pre-mutation.
    B0 = (G-D) * np.array([1 if color[j] == 0 else -1 for j in range(n)], dtype=object)
    I = np.eye(n, dtype=object)
    E = np.vstack([B0, I])
    E0 = E.copy()
    returns, signs = [], Counter()
    for sweep in range(1, h+hp+1):
        for batch in (0, 1):
            start = E[:n].copy()
            for k in range(n):
                if color[k] != batch:
                    continue
                # Check on the actual intermediate matrix, at BOTH colors.
                assert np.array_equal(E[:n,k], G[:,k]-D[:,k])
                assert np.array_equal(E[k,:], D[k,:]-G[k,:])
                c = E[n:, k]
                assert c.any() and (min(c) >= 0 or max(c) <= 0)
                signs[ds[k], "+" if min(c) >= 0 else "-"] += 1
                col, row = E[:, k:k+1].copy(), E[k:k+1, :].copy()
                E += np.maximum(col,0)*np.maximum(row,0) - np.maximum(-col,0)*np.maximum(-row,0)
                E[:, k] = -col[:, 0]
                E[k, :] = -row[0, :]
            assert np.array_equal(E[:n], -start)
        if np.array_equal(E, E0):
            returns.append(sweep)
    assert returns and returns[-1] == h+hp
    # (B,C)=(B0,I) is the principal-coefficient period criterion for the
    # unrestricted labeled Y-seed, including when B0 is singular.
    print(name, "n,h,h'=", (n,h,hp), "rank(B)=", sp.Matrix(B0.tolist()).rank(),
          "principal returns=", returns,
          "class:(size,negative c,positive c)=",
          {d:(ds.count(d), signs[d,"-"], signs[d,"+"]) for d in sorted(set(ds))},
          flush=True)

for a,b in [(2,2),(2,3),(3,5)]:
    audit(f"A{a} x A{b}", *product(path(a),path(b)), a+1,b+1)

# Non-tensor: path 0-1-2-3-4; fork center 5, leaves 6,7,8.
G = adj(9, [(0,1),(1,2),(2,3),(3,4),(5,6),(5,7),(5,8)])
D = adj(9, [(0,6),(4,6),(1,5),(3,5),(2,7),(2,8)])
audit("mixed A5/D4 versus 3A3", G,D,6,4)

A = path(3)
Z = np.zeros_like(A)
audit("equal-h non-tensor A3 twist", np.block([[A,Z],[Z,A]]),
      np.block([[Z,A],[A,Z]]),4,4)

G,D = product(path(3),path(5))
orbits = [sorted({i,14-i}) for i in range(8)]
audit("diagonally folded A3 x A5",fold(G,orbits),fold(D,orbits),4,6)

# Four distinct symmetrizer classes: do not assume the skew-symmetrizable
# Rogers identity has an unweighted sum.
G2 = np.array([[0,3],[1,0]], dtype=object)
B2 = np.array([[0,2],[1,0]], dtype=object)
audit("valued G2 x B2", *product(G2,B2),6,4)
```

```python
from itertools import combinations
from fractions import Fraction
from random import Random
from collections import Counter
import networkx as nx
import numpy as np
from scipy.sparse import csr_matrix

def subspaces(r, k):
    for piv in combinations(range(r), k):
        free = [(i, b) for i, p in enumerate(piv)
                for b in range(p + 1, r) if b not in piv]
        for choice in range(1 << len(free)):
            rows = [1 << p for p in piv]
            for t, (i, b) in enumerate(free):
                if choice >> t & 1:
                    rows[i] |= 1 << b
            span = [0]
            for v in rows:
                span += [a ^ v for a in span]
            yield sum(1 << (a - 1) for a in span if a)

class BinaryTest:
    def __init__(self, r):
        self.r = r
        self.S = [list(subspaces(r, k)) for k in range(r + 1)]
        self.L, self.U = {}, {}
        for j in range(1, r + 1):
            for i in range(j):
                ind, ptr = [], [0]
                for g in self.S[j]:
                    ind.extend(a for a, f in enumerate(self.S[i]) if f & g == f)
                    ptr.append(len(ind))
                z = csr_matrix((np.ones(len(ind), dtype=np.int64), ind, ptr),
                               shape=(len(self.S[j]), len(self.S[i])))
                self.L[i, j], self.U[i, j] = z, z.T.tocsr()

    def flats(self, E):
        # A k-space, k>=2, is spanned iff two different hyperplanes in it are spanned.
        V = [np.ones(1, dtype=bool), np.array([bool(f & E) for f in self.S[1]])]
        for j in range(2, self.r + 1):
            V.append((self.L[j-1, j] @ V[-1]) >= 2)
        assert V[-1][0]
        return V

    def compute(self, E, certificate=False):
        r, V = self.r, self.flats(E)
        lo, hi = [np.ones(1, dtype=np.int64)], [None] * r + [np.ones(1, dtype=np.int64)]
        for j in range(1, r + 1):
            lo.append(-V[j].astype(np.int64) * sum(self.L[i, j] @ lo[i] for i in range(j)))
        for i in reversed(range(r)):
            hi[i] = -V[i].astype(np.int64) * sum(self.U[i, j] @ hi[j] for j in range(i+1, r+1))
        N = abs(int(lo[r][0]))
        assert N == abs(int(hi[0][0]))
        A = {i: abs(int(lo[i] @ hi[i])) for i in range(1, r-1)}
        B = {}
        for i in range(1, r-3):
            # Invert zeta on a row seeded with m(0,F) at rank i.
            row = {i: abs(lo[i])}
            for j in range(i+1, r-1):
                row[j] = -V[j].astype(np.int64) * sum(self.L[k, j] @ row[k] for k in range(i, j))
                if j >= i+2:
                    B[i, j] = abs(int(row[j] @ hi[j]))
        slack = {p: A[p[0]] * A[p[1]] - N * b for p, b in B.items()}
        g1 = sum(a-N for a in A.values())
        g2 = sum(b-A[i]-A[j]+N for (i,j), b in B.items())
        D = g1*g1 - 4*N*g2
        if certificate:
            # Independently solve the top column of Q H* = Z, retaining all coefficients.
            H = {}
            for i in reversed(range(r+1)):
                h = np.zeros((len(V[i]), r+1), dtype=np.int64)
                h[:, r-i] = (-1)**(r-i)
                for j in range(i+1, r+1):
                    d = j-i
                    c = self.U[i, j] @ H[j]
                    for s in range(d+1):
                        h[:, s:] -= (-1)**d * c[:, :r+1-s]
                H[i] = V[i][:, None] * h
            from math import comb
            expected = [sum(a*comb(r-1-2*k, s-k) for k,a in enumerate((N,g1,g2))
                            if 0 <= s-k <= r-1-2*k) for s in range(r+1)]
            assert H[0][0].tolist() == expected
            return N, A, B, slack, (N,g1,g2), D, expected[:-1]
        return N, A, B, slack, D

def mask(points):
    return sum(1 << (p-1) for p in set(points))

rng = Random(730031)
atlas = nx.graph_atlas_g()
for r in (5, 6):
    T = BinaryTest(r)
    basis = {1 << i for i in range(r)}
    allpts = set(range(1, 1 << r))
    families = {"atlas": [], "dense-flat": [], "random": []}
    for G in atlas:
        if len(G) == r+1 and nx.is_connected(G):
            # Reduced binary incidence columns; delete the row of vertex r.
            pts = [((1 << i) ^ (1 << j)) & ((1 << r)-1) for i,j in G.edges()]
            families["atlas"].append(mask(pts))
    for k in range(2, r):
        core = set(range(1, 1 << k))
        rest = sorted(allpts-core-basis)
        for t in sorted({0, 1, 2, 3, 5, len(rest)//3, len(rest)//2, len(rest)-1, len(rest)}):
            if 0 <= t <= len(rest):
                for _ in range(4):
                    families["dense-flat"].append(mask(core | basis | set(rng.sample(rest,t))))
    pool = sorted(allpts-basis)
    for _ in range(240):
        families["random"].append(mask(basis | set(rng.sample(pool,rng.randrange(len(pool)+1)))))
    for name, examples in families.items():
        low, signs, negD = {}, Counter(), 0
        for E in sorted(set(examples)):
            N,A,B,sl,D = T.compute(E)
            negD += D < 0
            for (i,j),s in sl.items():
                signs[i,j,(s>0)-(s<0)] += 1
                entry = (Fraction(s,A[i]*A[j]), E)
                if (i,j) not in low or entry < low[i,j]:
                    low[i,j] = entry
            if D < 0:
                print("CONJECTURE CANDIDATE",r,name,E,T.compute(E,True),flush=True)
                raise SystemExit
        print("rank/family/count",r,name,len(set(examples)),"slack signs",sorted(signs.items()),
              "negative discriminants",negD)
        print("minimum slack/(Ai Aj), point mask", sorted(low.items()))
        p = min(low,key=lambda p: low[p])
        E = low[p][1]
        print("closest pair",p,"binary columns",[v for v in sorted(allpts) if E >> (v-1) & 1],
              "N,A,B,slacks,gamma,D,H* ascending",T.compute(E,True),flush=True)
```

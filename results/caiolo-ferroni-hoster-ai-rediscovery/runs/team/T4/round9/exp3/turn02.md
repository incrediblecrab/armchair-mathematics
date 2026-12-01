```python
from itertools import combinations
from math import gcd, comb, factorial
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import numpy as np

E = ["".join(e) for e in combinations("123456", 2)]
K = ["".join(e) for e in combinations("12345", 2)]
cones = K + ["16", "26"]
U = ["123", "146", "256", "345"]
C = ["124", "135", "156", "236", "245", "346"]
def boundary(tri):
    a, b, c = tri
    return tuple(int(e in (a+b, b+c)) - int(e == a+c) for e in E)

cols = [boundary(t) for t in U] + [tuple(int(e == j) for e in E) for j in cones]
graphs = [(pair, D, 15 | sum(1 << (4+i) for i, e in enumerate(cones)
                              if e not in D and (i < 10 or pair)))
          for pair in (False, True) for n in range(3) for D in combinations(K, n)]
goals = {A for _, _, A in graphs}
N = 1 << 16
masks = np.arange(N, dtype=np.int32)
sub8 = [np.array([j for j in range(i+1) if j & i == j], dtype=np.int32) for i in range(256)]
def subsets(A):
    return ((sub8[A >> 8][:, None] << 8) | sub8[A & 255]).ravel()

def direct_ranks(binary):
    def insert(basis, v):
        if binary:
            v = tuple(a % 2 for a in v)
        for j in range(15):
            if not v[j]:
                continue
            row = basis[j]
            if row is None:
                return basis[:j] + (v,) + basis[j+1:]
            if binary:
                v = tuple(a ^ b for a, b in zip(v, row))
            else:
                p, q = row[j], v[j]
                v = tuple(p*a-q*b for a, b in zip(v, row))
                g = gcd(*v)
                if g > 1:
                    v = tuple(a//g for a in v)
        return basis
    B = (None,)*15
    for t in C:
        B = insert(B, boundary(t))
    assert sum(row is not None for row in B) == 6
    R = np.empty(N, dtype=np.int8)
    def visit(i, A, B, r):
        R[A] = r
        for j in range(i, 16):
            B1 = insert(B, cols[j])
            visit(j+1, A | (1 << j), B1, r + (B1 is not B))
    visit(0, 0, B, 0)
    return R

def flag_gamma(R):
    cl = masks.copy()
    for i in range(16):
        cl[R[masks | (1 << i)] == R] |= 1 << i
    needed = np.zeros(N, dtype=bool)
    for A in goals:
        S = subsets(A)
        needed[S[(cl[S] & A) == S]] = True
    # In the minimum-element EL-labeling, flag h counts saturated chains
    # with a prescribed descent set. Count stable ascents by their number,
    # forbidding a final ascent at the reported endpoint (Theorem 4.9).
    assert factorial(16) < 1 << 64
    down, up = {}, {}
    G, H = {}, {}
    for aa in np.flatnonzero(needed)[1:]:
        A = int(aa)
        r = int(R[A])
        desc, asc = [0]*16, [0]*16
        if r == 1:
            desc[(A & -A).bit_length()-1] = 1
        else:
            S = subsets(A)
            for bb in S[(R[S] == r-1) & ((cl[S] & A) == S)]:
                B = int(bb)
                diff = A ^ B
                q = (diff & -diff).bit_length()-1
                desc[q] += down[B][q]
                asc[q] += up[B][q]
        if A in goals:
            counts = sum(desc)
            g = tuple((counts >> (64*k)) % (1 << 64) for k in range((r-1)//2+1))
            assert counts >> (64*len(g)) == 0
            h = [0]*r
            for k, v in enumerate(g):
                for i in range(r-2*k):
                    h[i+k] += v*comb(r-1-2*k, i)
            G[A], H[A] = g, tuple(h)
        d, u = [0]*16, [0]*16
        acc = 0
        for q in reversed(range(16)):
            d[q] = acc
            acc += desc[q]+asc[q]
        acc = 0
        for q in range(16):
            u[q] = acc << 64
            acc += desc[q]
        down[A], up[A] = d, u
    return G, H

G = {}
expected = {"Q": "ccd110339ba65ae3d992ad09ba1d3cc81842ea3ca74819916f4f5cddd6810091",
            "F2": "d82dc3524b33e234646c86f85eaa58ca6a8009408b4dee97152a89acebbdb86c"}
for field in expected:
    G[field], H = flag_gamma(direct_ranks(field == "F2"))
    digest = sha256("\n".join(",".join(map(str, H[A])) for _, _, A in graphs).encode()).hexdigest()
    print("independent flag reconstruction", field, len(H), digest, flush=True)
    assert digest == expected[field]
    for pair, D, A in graphs:
        if not D:
            print("full graph gamma", field, pair, G[field][A])
for pair in (False, True):
    signs = Counter(tuple((a>b)-(a<b) for a,b in zip(G["Q"][A], G["F2"][A]))
                    for p, _, A in graphs if p == pair)
    print("coefficientwise gamma comparison Q-F2", pair, signs)
    polys = {G[f][A] for f in G for p, _, A in graphs if p == pair}
    runs = []
    for k in range(-14, 9):
        t = -Fraction(2)**k
        vals = [sum(v*t**j for j,v in enumerate(g)) for g in polys]
        sg = 1 if min(vals) > 0 else -1 if max(vals) < 0 else 0
        if runs and sg == runs[-1][0]:
            runs[-1][2] = k
        else:
            runs.append([sg,k,k])
    print("uniform gamma sign runs at t=-2^k (sign,first k,last k)", pair, runs)
```

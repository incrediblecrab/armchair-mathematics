```python
from itertools import combinations, combinations_with_replacement
from math import comb, prod
import numpy as np
import sympy as sp

x = sp.Symbol("x")
lines = {sum(1 << (int(i)-1) for i in s)
         for s in "123 456 157 247 168 348 269 359".split()}

def chow(abc, pappus):
    cap = (1,)*6 + abc
    dims = tuple(h+1 for h in cap)
    dep = lines | ({448} if pappus else set())  # bits for 7,8,9
    rk = np.array([2 if s in dep else min(3, s.bit_count())
                   for s in range(512)], dtype=int)
    f = np.indices(dims, dtype=int)
    c = [h-fi for h, fi in zip(cap, f)]
    support = sum((ci > 0) * (1 << i) for i, ci in enumerate(c))
    flat = np.ones(dims, dtype=bool)
    for i, ci in enumerate(c):
        flat &= (ci != 1) | (rk[support ^ (1 << i)] == rk[support])
    rank = (f.sum(axis=0) - 3 + rk[support]).ravel()
    r = sum(cap)-3
    layer = [np.flatnonzero(flat.ravel() & (rank == k)) for k in range(r+1)]
    n = prod(dims)
    assert layer[0].tolist() == [0] and layer[r].tolist() == [n-1]

    # A[g] is the coefficient vector of F*_{0,g}. For each source
    # rank k, Z[g] sums its contributions over actual subsets of g.
    A = np.zeros((n, r+1), dtype=object)
    A[0, 0] = 1
    H = np.zeros(r+1, dtype=object)
    xH = np.zeros(r+1, dtype=object)
    for k, idx in enumerate(layer):
        Z = np.zeros((n, k+1), dtype=object)
        Z[idx] = A[idx, :k+1]
        tensor = Z.reshape(dims + (k+1,))
        for axis, h in enumerate(cap):
            v = np.moveaxis(tensor, axis, 0)
            for g in range(h, 0, -1):
                for u in range(g):
                    m = comb(g, u)
                    v[g] += v[u] if m == 1 else m*v[u]
        for j in range(k+1, r+1):
            d = j-k
            target = layer[j]
            term = Z[target] if d % 2 else -Z[target]
            block = A[target, :j+1]
            for t in range(d+1):
                block[:, t:t+k+1] += term
            A[target, :j+1] = block
        d = r-k
        signed = (-1)**d * Z[-1]
        H[d:] += signed
        xH[:k+1] += signed

    # The two identities of Prop. 4.7 must agree coefficient by coefficient.
    assert H[-1] == xH[0] == 0 and np.array_equal(H[:-1], xH[1:])
    h = list(map(int, H[:-1]))
    assert h == h[::-1]
    # Independent constant-term check: T_{N*}(1,0) = T_N(0,1).
    bases = sum(prod(cap[i] for i in S) for S in combinations(range(9), 3)
                if sum(1 << i for i in S) not in dep)
    pairs = sum(a*b for a, b in combinations(cap, 2))
    assert h[0] == bases-pairs+sum(cap)-1
    return sp.Poly.from_list(h[::-1], x, domain=sp.ZZ)

def sturm(p):
    q = p.sqf_part()
    seq = [q, q.diff()]
    while seq[-1].degree() > 0:
        b = seq[-1]
        # Positive leading coefficient makes prem a positive multiple of rem.
        v = -seq[-2].prem(b if b.LC() > 0 else -b)
        assert not v.is_zero
        seq.append(v.primitive()[1])
    def variations(values):
        signs = [a > 0 for a in map(int, values) if a]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (q.degree(), variations(s.LC()*(-1)**s.degree() for s in seq),
            variations(s.TC() for s in seq))

def gamma(p):
    d = p.degree()
    g = []
    for i in range(d//2+1):
        g.append(int(p.nth(i)) - sum(g[j]*comb(d-2*j, i-j) for j in range(i)))
    return g

def between(lo, hi):
    # Prefer unit fractions, then dyadics, strictly inside the certified gap.
    k = int(sp.floor(-1/lo))+1
    if k > 0 and lo < -sp.Rational(1,k) < hi:
        return -sp.Rational(1,k)
    k = 1
    while True:
        t = sp.Rational(sp.floor(lo*k)+1, k)
        if t < hi:
            return t
        k *= 2

by_degree = {}
for abc in combinations_with_replacement(range(1,5), 3):
    P, Q = (chow(abc, status) for status in (True, False))
    d = P.degree()
    assert d == Q.degree() == 2+sum(abc)
    assert Q.TC()-P.TC() == prod(abc)
    checks = [sturm(p) for p in (P,Q)]
    print(abc, "degree", d, "(square-free degree,V(-inf),V(0))", checks, flush=True)
    if abc in ((1,1,1), (1,2,4), (4,4,4)):
        print("gamma in Pappus, relaxed order:", gamma(P), gamma(Q), flush=True)
    if any(v-w != s or p.TC() == 0 for (s,v,w),p in zip(checks,(P,Q))):
        print("INVESTIGATE", abc, P.all_coeffs(), Q.all_coeffs(), flush=True)
        continue

    joint = sp.intervals([P.as_expr(), Q.as_expr()], eps=sp.Rational(1,10**8))
    positions = [[j for j, (_, mult) in enumerate(joint)
                  for _ in range(mult.get(i,0))] for i in range(2)]
    assert all(len(pos) == d for pos in positions)
    bad = [i for i in range(d-1)
           if max(pos[i] for pos in positions) > min(pos[i+1] for pos in positions)]
    if bad:
        print("NO COMMON INTERLACER", abc, "gap indices", bad,
              "joint rational isolators with owners 0=P,1=relaxed:", joint, flush=True)
    for p, pos in zip((P,Q), positions):
        by_degree.setdefault(d, []).append((p, [joint[j][0] for j in pos]))

# Try a stronger, compact certificate: common rational separators for all
# tested polynomials of each degree, not merely for each matched pair.
for d, rows in sorted(by_degree.items()):
    right = []
    for i in range(d//2, d-1):
        lo = max(bounds[i][1] for _, bounds in rows)
        hi = min(bounds[i+1][0] for _, bounds in rows)
        if lo >= hi:
            break
        right.append(between(lo,hi))
    else:
        separators = [1/t for t in reversed(right)] + ([-1] if d%2 == 0 else []) + right
        def alternates(p):
            signs = [(-1)**d*sp.sign(p.LC()), *(sp.sign(p.eval(t)) for t in separators),
                     sp.sign(p.TC())]
            return len(signs) == d+1 and all(a*b == -1 for a,b in zip(signs,signs[1:]))
        if all(alternates(p) for p,_ in rows):
            print("rank", d+1, "polynomials", len(rows),
                  "verified common separators in (-1,0):", right, flush=True)
```

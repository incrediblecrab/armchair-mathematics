```python
from itertools import combinations_with_replacement, product
from math import comb
from fractions import Fraction
from collections import defaultdict
import numpy as np
import sympy as sp

pairs = (3, 12, 48, 192)
forbidden = {pairs[i] | pairs[j] for i, j in ((0,1),(0,2),(0,3),(1,2),(1,3))}
bases = [b for b in range(256) if b.bit_count() == 4 and b not in forbidden]
assert len(bases) == 65
vr = np.array([max((b & s).bit_count() for b in bases) for s in range(256)])
t = sp.Symbol("t")

def compute(k):
    n = sum(k)
    masks = np.arange(1 << n)
    sizes = np.fromiter((i.bit_count() for i in range(1 << n)), dtype=int)
    support = np.zeros_like(masks)
    offset = 0
    for e, ke in enumerate(k):
        block = ((1 << ke) - 1) << offset
        support |= ((masks & block) != block).astype(int) << e
        offset += ke
    rk = sizes - 4 + vr[support]
    r = int(rk[-1])
    flat = np.ones(1 << n, dtype=bool)
    for i in range(n):
        bit = 1 << i
        flat &= ((masks & bit) != 0) | (rk[masks | bit] > rk)
    levels = [np.flatnonzero(flat & (rk == j)) for j in range(r + 1)]
    assert levels[0].tolist() == [0] and levels[r].tolist() == [(1 << n) - 1]

    # Bottom row of F* by Prop. 4.6; accumulate H* by Prop. 4.7.
    F = np.zeros((1 << n, r + 1), dtype=object)
    F[0, 0] = 1
    H = [0] * (r + 1)
    for j, ids in enumerate(levels):
        v = F[ids, :j+1]
        q = r - j
        for i, z in enumerate(v.sum(axis=0)):
            H[q+i] += (-1)**q * int(z)
        if j == r:
            break
        S = np.zeros((1 << n, j+1), dtype=object)
        S[ids] = v
        for b in range(n):
            halves = S.reshape(-1, 2, 1 << b, j+1)
            halves[:, 1] += halves[:, 0]
        for h in range(j+1, r+1):
            dest = levels[h]
            summands = S[dest]
            if (h-j) % 2 == 0:
                summands = -summands
            for shift in range(h-j+1):
                F[dest, shift:shift+j+1] += summands

    assert H.pop() == 0 and H == H[::-1]
    mu = sum((-1)**int(s) for s in sizes[rk == r])
    assert H[0] == (-1)**r * mu > 0
    residual = H[:]
    G = []
    d = r - 1
    for j in range(d//2 + 1):
        a = residual[j]
        G.append(a)
        for i in range(d-2*j+1):
            residual[i+j] -= a * comb(d-2*j, i)
    assert not any(residual)
    while G[-1] == 0:
        G.pop()
    return r, sum(map(len, levels)), G

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(G):
    p = sp.Poly.from_list(G[::-1], t, domain=sp.QQ)
    sf = p.sqf_part()
    seq = sf.sturm()
    left = variations([(-1)**f.degree() * sp.sign(f.LC()) for f in seq])
    right = variations([sp.sign(f.eval(0)) for f in seq])
    return p.degree(), sf.degree(), left, right

patterns = list(combinations_with_replacement(range(3), 2))
byrank = defaultdict(list)
total = 0
print("doubled counts (A,B,C,D); rank; #flats; G ascending; (deg,sqfdeg,V(-inf),V(0))")
for (a,b),(c,d) in product(patterns, repeat=2):
    profile = (a,b,c,d)
    k = tuple(z for count in profile for z in ([2]*count + [1]*(2-count)))
    r, nf, G = compute(k)
    cert = sturm(G)
    weight = (1 + (a != b)) * (1 + (c != d))
    for count in profile:
        weight *= comb(2, count)
    total += weight
    byrank[r].append((profile, G, cert))
    print(profile, r, nf, G, cert, flush=True)
    if cert[2] - cert[3] < cert[1]:
        print("DEFICIT: multiplicities", k, flush=True)

assert total == 256 and sum(map(len, byrank.values())) == 36
print("Covered labeled choices:", total)

# Seek short, shared exact sign certificates to summarize each rank.
def sign_at(G, x):
    a, b = x.numerator, x.denominator
    v = sum(c * a**i * b**(len(G)-1-i) for i, c in enumerate(G))
    return (v > 0) - (v < 0)

for r, rows in sorted(byrank.items()):
    m = len(rows[0][1])-1
    if not all(len(g) == m+1 and g[-1] > 0 and g[0] > 0 for _,g,_ in rows):
        continue
    signs = [(-1)**m]
    pts = []
    for e in range(16, -49, -1):
        if len(pts) == m-1:
            break
        x = -Fraction(2)**e
        if all(sign_at(g, x) == -signs[-1] for _,g,_ in rows):
            pts.append(str(x))
            signs.append(-signs[-1])
    print("rank", r, "profiles", len(rows), "degree", m,
          "common interior separators", pts, "complete", len(pts) == m-1)
```

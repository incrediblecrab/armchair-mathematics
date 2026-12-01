```python
from collections import Counter
from math import comb
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix

old = list(range(1, 8)) + [8, 16, 32, 64] + [
    (1 << i) | (1 << (i + 3)) | (1 << (i + 4)) for i in range(3)
]
spaces = {frozenset([0])}
for e in old:
    spaces |= {W.union(a ^ e for a in W) for W in spaces}
rows = sorted((len(W).bit_length() - 1,
               sum(1 << j for j, e in enumerate(old) if e in W), W)
              for W in spaces)
n = len(rows)
rank = [r for r, f, W in rows]
mask = [f for r, f, W in rows]
levels = [[i for i in range(n) if rank[i] == r] for r in range(8)]
up = [[] for _ in rows]
down_bits = [0] * n
for r in range(7):
    for i in levels[r]:
        for j in levels[r + 1]:
            if mask[i] & mask[j] == mask[i]:
                up[i].append(j)
                down_bits[j] |= 1 << i

contains = [sum(1 << i for i, (_, _, W) in enumerate(rows) if v in W)
            for v in range(128)]
def cut_score(L):
    cut = contains[L[0]] & contains[L[1]]
    remaining, score = cut, 0
    while remaining:
        bit = remaining & -remaining
        remaining ^= bit
        score += not (down_bits[bit.bit_length() - 1] & cut)
    return score

invisible = set(range(1, 128)) - set(old)
scores = {(a, b, a ^ b): cut_score((a, b, a ^ b))
          for a in invisible for b in invisible
          if a < b < (a ^ b) and (a ^ b) in invisible}
seed = (9, 34, 43)
chosen = [seed] + sorted((L for L in scores if L != seed),
                         key=lambda L: (-scores[L], L))[:12]
print("old flat counts", list(map(len, levels)), "invisible lines", len(scores),
      "minimal-cut score histogram", sorted(Counter(scores.values()).items()),
      flush=True)

def extended_flats(L, m):
    # The old part of any extended flat is itself an old flat.
    # Check every old one-element enlargement via the old upper covers.
    deficits = [2 - (sum(v in W for v in L) + 1).bit_length() + 1
                for _, _, W in rows]
    assert set(deficits) <= {0, 1, 2}
    rk = [[r + min(k, d) for r, d in zip(rank, deficits)] for k in range(3)]
    result = [[] for _ in range(8)]
    for k in range(3):
        for i, r in enumerate(rk[k]):
            if k < 2 and rk[k + 1][i] == r:
                continue
            if any(rk[k][j] == r for j in up[i]):
                continue
            new = ([0] if k == 0 else
                   [1 << j for j in range(m)] if k == 1 else [(1 << m) - 1])
            result[r].extend(mask[i] | (s << len(old)) for s in new)
    assert result[0] == [0] and result[7] == [(1 << (len(old) + m)) - 1]
    return [np.array(layer, dtype=np.int64) for layer in result]

def compute(L, m):
    layers = extended_flats(L, m)
    # Integer flag counts fit in int64: each flag refines to a maximal
    # chain, and each maximal chain is determined by its seven labels.
    flags = [None]
    aug = [np.ones((1, 1), dtype=np.int64)]
    for r in range(1, 8):
        nr = len(layers[r])
        C = np.ones((nr, 1 << (r - 1)), dtype=np.int64)
        F = np.zeros((nr, r + 1), dtype=np.int64)
        correction = np.zeros_like(F)
        for s in range(r):
            incidence = csr_matrix((layers[r][:, None] & layers[s]) == layers[s])
            if s:
                C[:, 1 << (s - 1):1 << s] = incidence @ flags[s]
            # Independent subflat recursion, Propositions 4.6 and 4.7.
            d = r - s
            V = ((-1) ** d) * (incidence @ aug[s])
            for j in range(d + 1):
                F[:, j:j + s + 1] -= V
            if r == 7:
                correction[:, d:d + s + 1] += V
        aug.append(F)
        flags.append(C)
    beta = list(map(int, flags[7][0]))
    maximal = beta[-1]
    for j in range(6):
        for S in range(64):
            if S & (1 << j):
                beta[S] -= beta[S ^ (1 << j)]
    assert min(beta) >= 0
    g = [0] * 4
    for S in range(32):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[63 ^ S]
    H = [sum(g[j] * comb(6 - 2*j, k - j) for j in range(4)
             if 0 <= k - j <= 6 - 2*j) for k in range(7)]
    assert (F + correction)[0].tolist() == H + [0]
    return g, H, maximal

m, z = sp.symbols("m z")
records = []
for L in chosen:
    A, H, f2 = compute(L, 2)
    G3, _, f3 = compute(L, 3)
    B = [v - a for a, v in zip(A, G3)]
    g = sum((a + (m - 2)*b)*z**i for i, (a, b) in enumerate(zip(A, B)))
    D = sp.Poly(sp.discriminant(g, z), m)
    iso = D.intervals(eps=sp.Rational(1, 1024))
    shifted = D.shift(2)
    drop = 2 - sp.Rational(A[3], B[3]) if B[3] else ("all" if not A[3] else None)
    print("line", L, "score", scores[L], "A=g2", A, "B=g3-g2", B,
          "maximal flags", (f2, f3), "degree drop", drop,
          "discriminant real isolators", iso, flush=True)
    if L == seed:
        print("seed H2 ascending", H, "seed discriminant ascending",
              list(reversed(D.all_coeffs())), flush=True)
    records.append((L, A, B, D, shifted))

print("componentwise minima of [w^i]disc(g_(2+w)), i=0..4:",
      [min(P.nth(i) for _, _, _, _, P in records) for i in range(5)])
print("distinct affine pencils", len({(tuple(A), tuple(B)) for _, A, B, _, _ in records}))
for p, q in [(1, 16), (1, 8), (1, 4), (1, 2), (1, 1), (2, 1)]:
    bounds = []
    for side in [1, 2]:
        values = [sum(row[side][i] * (-p)**i * q**(3-i) for i in range(4))
                  for row in records]
        bounds.append((min(values), max(values)))
    print("q^3*(A,B) at z =", -sp.Rational(p, q), "ranges", bounds)
```

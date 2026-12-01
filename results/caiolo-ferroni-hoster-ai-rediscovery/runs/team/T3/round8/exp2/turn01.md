```python
from collections import defaultdict
from functools import lru_cache
from math import comb, gcd
import numpy as np
import sympy as sp

I = (-3, -2, -1, 1, 2, 3)
pairs = [(i, j) for i in I for j in (i, -i)]
pairs += [(1, 2), (1, -2), (2, 1), (-2, 1)]
params = [(3, 3), (4, 3), (3, 4), (7, 3), (3, 7),
          (4, 4), (7, 7), (4, 7), (7, 4)]
ks = (0, 1, 2, 4)
t = sp.Symbol("t")
scale = 10**8

def subset_ranks(p, q):
    cols = []
    for i, j in pairs:
        y = p if j == 3 else -q if j == -3 else j
        cols.append(tuple(i**a * y**b for a in range(3) for b in range(3)))
    n = len(cols)
    ranks = bytearray(1 << n)
    basis = [None] * 9

    def reduce_column(v):
        for j in range(9):
            a = v[j]
            if not a:
                continue
            w = basis[j]
            if w is None:
                g = gcd(*v[j:]) * (1 if a > 0 else -1)
                return j, tuple(x // g for x in v)
            g = gcd(a, w[j])
            b, c = w[j] // g, a // g
            v = (0,) * (j + 1) + tuple(b*x - c*y for x, y in zip(v[j+1:], w[j+1:]))
        return -1, None

    def visit(i, mask, rank):
        if i < 0:
            ranks[mask] = rank
            return
        if rank == 9:
            length = 1 << (i + 1)
            ranks[mask:mask+length] = b"\x09" * length
            return
        visit(i - 1, mask, rank)
        j, w = reduce_column(cols[i])
        if j >= 0:
            basis[j] = w
        visit(i - 1, mask | (1 << i), rank + (j >= 0))
        if j >= 0:
            basis[j] = None

    visit(n - 1, 0, 0)
    for axis in (0, 1):
        for value in I:
            m = sum(1 << e for e, pair in enumerate(pairs) if pair[axis] == value)
            s = m
            while s:
                assert ranks[s] == min(3, s.bit_count())
                s = (s - 1) & m
    return np.frombuffer(ranks, dtype=np.uint8)

def flag_counts(ranks, n):
    R = int(ranks[-1])
    flat = np.ones(1 << n, dtype=bool)
    for i in range(n):
        v = ranks.reshape(-1, 2, 1 << i)
        flat.reshape(v.shape)[:, 0, :] &= v[:, 0, :] != v[:, 1, :]
    levels = [np.flatnonzero(flat & (ranks == j)) for j in range(R)]
    alpha = [0] * (1 << (R - 1))

    def extend(j, used, counts):
        alpha[used] = int(counts.sum())
        if j == R - 1:
            return
        z = np.zeros(1 << n, dtype=np.int64)
        z[levels[j]] = counts
        for i in range(n):
            v = z.reshape(-1, 2, 1 << i)
            v[:, 1, :] += v[:, 0, :]
        for h in range(j + 1, R):
            extend(h, used | (1 << (h - 1)), z[levels[h]])

    # Every partial flag extends to a maximal flag, which is determined by
    # its distinct cover labels. Even 16! is below the signed int64 limit.
    extend(0, 0, np.array([1], dtype=np.int64))
    return alpha

@lru_cache(None)
def chain_weight_41(r, mask):
    # Expand every interval Mobius number into signed strict chains.
    # For one refined chain, sum over all possible original breakpoints.
    ranks = [0] + [j for j in range(1, r) if mask & (1 << (j-1))] + [r]
    m = len(ranks) - 1
    w = [[0] * r for _ in ranks]
    w[m][0] = 1
    for i in range(m - 1, -1, -1):
        for j in range(i + 1, m + 1):
            for shift in range(1, ranks[j] - ranks[i]):
                for a in range(r - shift):
                    w[i][a+shift] += w[j][a]
    return tuple((-1)**(r+m) * sum(v[a] for v in w) for a in range(r))

def polynomials(r, all_flags):
    d = r - 1
    f = all_flags[:1 << d]
    beta = f.copy()
    for i in range(d):
        for m in range(1 << d):
            if m & (1 << i):
                beta[m] -= beta[m ^ (1 << i)]
    assert min(beta) >= 0
    gamma = [0] * (1 + d//2)
    for s in range(1 << (d-1)):
        if not (s & (s << 1)):
            gamma[s.bit_count()] += beta[((1 << d)-1) ^ s]
    H = [0] * r
    for m, count in enumerate(f):
        for i, w in enumerate(chain_weight_41(r, m)):
            H[i] += count*w
    expansion = [0] * r
    for i, g in enumerate(gamma):
        for j in range(d - 2*i + 1):
            expansion[i+j] += g * comb(d - 2*i, j)
    assert H == expansion and H == H[::-1]
    return tuple(gamma), tuple(H)

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

@lru_cache(None)
def roots(g):
    P = sp.Poly.from_list(list(reversed(g)), gens=t, domain=sp.QQ)
    Q = P.exquo(P.gcd(P.diff()))
    seq = Q.sturm()
    vm = variations([sp.sign(h.LC()) * (-1)**int(h.degree()) for h in seq])
    vz = variations([sp.sign(h.eval(0)) for h in seq])
    intervals = Q.intervals(eps=sp.Rational(1, 10**12))
    boxes = tuple((int(sp.floor(a*scale)), int(sp.ceiling(b*scale)))
                  for (a, b), _ in intervals)
    return int(Q.degree()), vm, vz, boxes

results = {}
diag = sum(1 << (2*i) for i in range(6))
for p, q in params:
    ranks = subset_ranks(p, q)
    print("RANKS (p,q), diagonal, antidiagonal, union, k=1,2,4:",
          (p, q), *(int(ranks[m]) for m in
                    [diag, diag << 1, 4095, 8191, 16383, 65535]), flush=True)
    for k in ks:
        n = 12 + k
        rk = ranks[:1 << n]
        flags = flag_counts(rk, n)
        for r in range(8, int(rk[-1]) + 1):
            results[p, q, k, r] = polynomials(r, flags)

for k in ks:
    for r in (8, 9):
        groups = defaultdict(list)
        for p, q in params:
            if (p, q, k, r) in results:
                groups[results[p, q, k, r]].append((p, q))
        for (g, H), members in groups.items():
            deg, vm, vz, _ = roots(g)
            print("CASE k,r; (p,q); G ascending; H ascending through center; "
                  "sqfdeg,V(-inf),V(0):", (k, r), members, g, H[:(r+1)//2], (deg, vm, vz))

print("TESTS", len(results), "DISTINCT POLYNOMIALS", len(set(results.values())))
for r in (8, 9):
    cases = [(key, g) for key, (g, H) in results.items() if key[-1] == r]
    good = all(roots(g)[1] - roots(g)[2] == roots(g)[0] == len(g)-1 for _, g in cases)
    print("RANK", r, "CASES", len(cases), "ALL SIMPLE NEGATIVE GAMMA ROOTS", good)
    if not good:
        continue
    boxes = [roots(g)[3] for _, g in cases]
    separators = []
    for i in range(len(boxes[0])-1):
        lo = max(b[i][1] for b in boxes)
        hi = min(b[i+1][0] for b in boxes)
        sep = None
        if lo < hi:
            for den in range(1, 10001):
                num = (lo*den)//scale + 1
                if num*scale < hi*den:
                    sep = (num, den)
                    break
        separators.append(sep)
    print("COMMON GAMMA SEPARATORS left-to-right", separators)

for p, q in params:
    g, _ = results[p, q, 0, 8]
    b = roots(g)[3]
    print("k=0,r=8", (p, q), "ROOT BOXES divided by", scale, b,
          "GAP BOXES", [(v[0]-u[1], v[1]-u[0]) for u, v in zip(b, b[1:])])
```

```python
from functools import cache
from itertools import product
from math import comb

# A mask records the distinct positive ranks visited by a weak chain.
def rank_mask(increments):
    rank = mask = 0
    for d in increments:
        if d:
            rank += d
            mask |= 1 << (rank - 1)
    return mask

@cache
def splits(mask):
    ranks = [i + 1 for i in range(mask.bit_length()) if mask >> i & 1]
    jumps = [b - a for a, b in zip([0] + ranks, ranks)]
    return [(rank_mask(a), rank_mask([d - v for d, v in zip(jumps, a)]))
            for a in product(*(range(d + 1) for d in jumps))]

def direct_sum(A, B):
    return [sum(A[a] * B[b] for a, b in splits(h)) for h in range(len(A))]

def line(s, K):
    return [0 if h.bit_length() > 2 else s if h & 1 else 1 for h in range(1 << K)]

def branch(s, K):
    L = line(s, 3)
    old = direct_sum(direct_sum(L, L), L)
    # Rank 4 is the unique new top; visiting it adds no choice.
    return [0 if h.bit_length() > 4 else old[h & 7] for h in range(1 << K)]

def gamma(flags, K):
    beta = flags.copy()
    for i in range(K):
        for h in range(1 << K):
            if h >> i & 1:
                beta[h] -= beta[h ^ (1 << i)]
    g = [0] * (1 + K // 2)
    for S in range(1 << (K - 1)):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[((1 << K) - 1) ^ S]
    return tuple(g)

def disc(g):
    if len(g) == 3:
        a, b, c = g
        return b*b - 4*a*c
    a, b, c, d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [b - a for a, b in zip(v, v[1:])]
    return out

def mixed(table):
    rows = [differences(row) for row in table]
    return list(zip(*(differences(list(col)) for col in zip(*rows))))

for name, block, K, k0, s0, ds in [
    ("lines", line, 6, 3, 4, 1),
    ("branches", branch, 5, 2, 3, 3),
]:
    # Proper flags use at most K nonzero ordinary components. Thus gamma
    # has bidegree <= (K,ds); the discriminant has degree 4 or 2 in gamma.
    power = 4 if K == 6 else 2
    dkD, dsD = power*K, power*ds
    ordinary = block(3, K)
    special = [block(s, K) for s in range(s0, s0 + dsD + 2)]
    repeated = [1] + [0] * ((1 << K) - 1)
    G = []
    for k in range(k0 + dkD + 2):
        if k >= k0:
            G.append([gamma(direct_sum(repeated, B), K) for B in special])
        repeated = direct_sum(repeated, ordinary)

    print(name, "base gamma:", G[0][0], "next exceptional size:", G[0][1])
    D = [[disc(g) for g in row] for row in G]
    C = mixed(D)
    assert all(v == 0 for v in C[-1]) and all(row[-1] == 0 for row in C)
    C = [row[:-1] for row in C[:-1]]
    print("base discriminant:", D[0][0])
    for j in range(dsD + 1):
        col = [row[j] for row in C]
        nz = [i for i, v in enumerate(col) if v]
        print("exceptional difference order", j, "nonzero repeat orders",
              (min(nz), max(nz), len(nz)) if nz else None,
              "minimum nonzero:", min((col[i] for i in nz), default=None))
    neg = [(i, j, v) for i, row in enumerate(C) for j, v in enumerate(row) if v < 0]
    print("negative Newton coefficients:", len(neg), neg[:4])
    print("negative grid witnesses:", [(k0+i, s0+j, G[i][j], v)
          for i, row in enumerate(D) for j, v in enumerate(row) if v < 0][:3])

    # Independently try fixed negative rational sign witnesses for G itself.
    signs = []
    for p, q in [(0,1),(1,64),(1,32),(1,16),(1,8),(1,4),(1,2),(1,1),(2,1),(4,1),(8,1)]:
        def val(g):
            return sum(c*(-p)**i*q**(len(g)-1-i) for i,c in enumerate(g))
        V = mixed([[val(g) for g in row[:ds+1]] for row in G[:K+1]])
        flat = [c for row in V for c in row]
        if V[0][0] > 0 and min(flat) >= 0:
            signs.append((-p,q,"+"))
        if V[0][0] < 0 and max(flat) <= 0:
            signs.append((-p,q,"-"))
    print("globally certified signs (numerator, denominator, sign):", signs)
```

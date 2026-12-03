```python
from itertools import product
from math import comb, prod
from collections import Counter
import numpy as np

def exponents(m, d):
    return sorted((e for e in product(range(d + 1), repeat=m + 1)
                   if sum(e) == d), reverse=True)

def normalize(p):
    a = next(x for x in p if x)
    return tuple(a*x % 3 for x in p)

def orbit_partition(m):
    unseen = {p for p in product(range(3), repeat=m + 1)
              if next((x for x in p if x), 0) == 1}
    orbits = []
    while unseen:
        p = start = min(unseen)
        orb = []
        while p in unseen:
            unseen.remove(p)
            orb.append(p)
            q = list(p)
            for i in ((0, 2) if m == 3 else range(m)):
                q[i] = (p[i] + p[i + 1]) % 3
            p = normalize(q)
        assert p == start
        orbits.append(orb)
    return sorted(orbits, key=lambda o: (-len(o), min(o)))

def evaluation(points, mons):
    return np.array([[prod(x**a for x, a in zip(p, e)) % 3 for e in mons]
                     for p in points], dtype=np.int64)

def all_ranks(matrix, lengths):
    # Each row has separate bit masks for coefficients 1 and 2.
    packed = [(sum(1 << j for j, a in enumerate(row) if a == 1),
               sum(1 << j for j, a in enumerate(row) if a == 2))
              for row in matrix.tolist()]
    groups = []
    off = 0
    for n in lengths:
        groups.append(packed[off:off+n])
        off += n
    ranks = bytearray(1 << len(groups))

    def dfs(i, mask, basis, rank):
        if i == len(groups):
            ranks[mask] = rank
            return
        dfs(i + 1, mask, basis, rank)
        basis = basis.copy()
        for a, b in groups[i]:
            while a | b:
                s = a | b
                bit = s & -s
                j = bit.bit_length() - 1
                entry = basis[j]
                if entry is None:
                    if b & bit:
                        a, b = b, a
                    basis[j] = (a, b, ~s)
                    rank += 1
                    break
                x, y, z = entry
                if a & bit:
                    x, y = y, x
                t = ~s
                a, b = (t & x) | (a & z) | (b & y), (t & y) | (b & z) | (a & x)
        dfs(i + 1, mask | (1 << i), basis, rank)

    dfs(0, 0, [None] * matrix.shape[1], 0)
    return ranks

def dense_certificate(E, lengths, mask):
    selected = np.repeat([bool(mask & (1 << i)) for i in range(len(lengths))], lengths)
    A = E[selected].copy()
    piv = []
    for j in range(A.shape[1]):
        k = len(piv)
        nz = np.flatnonzero(A[k:, j])
        if not len(nz):
            continue
        u = k + int(nz[0])
        A[[k, u]] = A[[u, k]]
        row = A[k] * A[k, j] % 3
        A = (A - A[:, j:j+1] * row) % 3
        A[k] = row
        piv.append(j)
    R = A[:len(piv)]
    residual = (E - E[:, piv] @ R) % 3
    return R, np.all(residual == 0, axis=1)

def experiment(m):
    O = orbit_partition(m)
    L = list(map(len, O))
    P = [p for orb in O for p in orb]
    assert len(O) == {3: 16, 4: 17}[m] and len(P) == (3**(m+1)-1)//2
    mons = exponents(m, 4)
    N = comb(m + 4, 4)
    omega = [e for e in mons if 4 not in e[1:m]]
    assert len(omega) == N-m+1
    E = evaluation(P, mons)
    D = evaluation(P, exponents(m, 2 if m == 3 else 4) + [(0,)*(m+1)])
    assert not np.any((E.T @ D) % 3)
    ranks = all_ranks(E, L)
    dual = all_ranks(D, L)
    F = len(ranks)-1
    assert ranks[F] + dual[F] == len(P)
    print("m", m, "orbit lengths", L, "full rank, dual rank", ranks[F], dual[F], flush=True)

    sizes = bytearray(F+1)
    for s in range(1, F+1):
        bit = s & -s
        sizes[s] = sizes[s ^ bit] + L[bit.bit_length()-1]
    H = [sum(a * 4**(m-1-i) for i, a in enumerate(e[:m])) for e in omega]
    stats = Counter()
    best = {}
    per_rank = {}
    for s in range(1, F+1):
        k = ranks[s]
        assert k == sizes[s] - dual[F] + dual[F ^ s]
        r = N-k
        assert r >= m
        # The closure is U-invariant. An omitted orbit belongs to it
        # precisely when adjoining the entire orbit leaves rank unchanged.
        c = s
        missing = F ^ s
        while missing:
            bit = missing & -missing
            missing ^= bit
            if ranks[s | bit] == k:
                c |= bit
        assert ranks[c] == k
        n = sizes[c]
        h = H[r-m]  # zero-based index of the (r-m+1)-st tuple
        delta = n-h
        stats["nonempty"] += 1
        stats["closed"] += c == s
        stats["equality"] += delta == 0
        stats["strict excess"] += delta > 0
        stats["input rank drop"] += sizes[s] > k
        stats["outside Thm 1.5"] += k >= 15
        per_rank[k] = max(per_rank.get(k, 0), n)
        for label, eligible in (("all", True), ("rank>=15", k >= 15),
                                ("input rank drop", sizes[s] > k)):
            if eligible:
                key = (delta, n, -s)
                if label not in best or key > best[label][0]:
                    best[label] = (key, s, c, k, r, h)
    print("counts:", dict(stats))
    print("max closure by increasing rank (rank:size):",
          " ".join(f"{k}:{per_rank[k]}" for k in sorted(per_rank)))
    for label, (key, s, c, k, r, h) in best.items():
        R, inside = dense_certificate(E, L, s)
        expected = np.repeat([bool(c & (1 << i)) for i in range(len(L))], L)
        assert len(R) == k and np.array_equal(inside, expected)
        print(label, "mask", hex(s), "closure mask", hex(c), "|Y|", sizes[s],
              "rank", k, "r", r, "lex tuple", omega[r-m], "H", h,
              "|V|", int(inside.sum()), "excess", key[0])
        if key[0] > 0:
            print("orbit minima in bit order:", [min(o) for o in O])
            print("RREF rows (quartic monomials descending lex):",
                  ["".join(map(str, row)) for row in R.tolist()])
    print("full mask", hex(F), "|V|", len(P), "r", N-ranks[F],
          "tuple", omega[N-ranks[F]-m], "H", H[N-ranks[F]-m], flush=True)

for m in (3, 4):
    experiment(m)
```

```python
from collections import Counter
from itertools import product
from math import comb

def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b

def dual_chow(n, lines):
    E = (1 << n) - 1
    assert all(3 <= L.bit_count() < n for L in lines)
    assert all((L & K).bit_count() <= 1
               for i, L in enumerate(lines) for K in lines[:i])

    def primal_rank(B):
        if B.bit_count() <= 2:
            return B.bit_count()
        return 2 if any((B & L) == B for L in lines) else 3

    rk = [A.bit_count() - 3 + primal_rank(E ^ A) for A in range(E + 1)]
    flats = [A for A in range(E + 1)
             if all(rk[A | b] > rk[A] for b in bits(E ^ A))]
    bottom, = [A for A in flats if rk[A] == 0]  # May contain a dual loop.
    h = {E: (1,)}
    for A in reversed(flats[:-1]):
        d = rk[E] - rk[A]
        p = [0] * d + [(-1)**d]
        counts = Counter()
        free = E ^ A
        sub = free
        while sub:
            T = A | sub
            if T in h:
                counts[rk[T] - rk[A], h[T]] += 1
            sub = (sub - 1) & free
        for (j, q), mult in counts.items():
            w = mult if j % 2 else -mult
            for i, c in enumerate(q):
                for k in range(j + 1):
                    p[i + k] += w * c
        assert p.pop() == 0 and p == p[::-1]
        h[A] = tuple(p)

    H = h[bottom]
    d = len(H) - 1
    residual = list(H)
    gamma = []
    for i in range(d // 2 + 1):
        a = residual[i]
        gamma.append(a)
        for k in range(d - 2*i + 1):
            residual[i + k] -= a * comb(d - 2*i, k)
    assert not any(residual)
    return H, tuple(gamma)

def discriminant(g):
    g = list(g)
    while g and g[-1] == 0:
        g.pop()
    if len(g) < 3:
        return 1  # No nonreal pair possible.
    if len(g) == 3:
        c, b, a = g
        return b*b - 4*a*c
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def histograms(n, s, budget):
    if s == n:
        yield ()
        return
    cost = comb(s, 2)
    for m in range(budget // cost + 1):
        for tail in histograms(n, s + 1, budget - m*cost):
            yield (m,) + tail

def packing_obstruction(n, hist):
    sizes = [s for s in range(n-1, 2, -1) for _ in range(hist[s-3])]
    if not sizes:
        return False
    # Every k-line union has at least sum(s_i) - binom(k,2) points.
    if any(sum(sizes[:k]) - comb(k, 2) > n for k in range(2, len(sizes)+1)):
        return True
    # Outside the largest line, the other lines use disjoint sets of pairs.
    return sum(comb(s-1, 2) for s in sizes[1:]) > comb(n-sizes[0], 2)

def predict(base, corrections, hist):
    return tuple(a + sum(m*q[i] for m, q in zip(hist, corrections))
                 for i, a in enumerate(base))

for n in range(8, 12):
    _, base = dual_chow(n, [])
    assert base[0] == comb(n-1, 3)
    corrections = []
    for s in range(3, n):
        _, gs = dual_chow(n, [(1 << s) - 1])
        corrections.append(tuple(a-b for a, b in zip(gs, base)))
    print("n", n, "uniform gamma", base, "corrections by increasing s", corrections)
    counts = Counter()
    best = None
    pending = []
    for hist in histograms(n, 3, comb(n, 2)):
        g = predict(base, corrections, hist)
        D = discriminant(g)
        counts["pair_budget"] += 1
        counts["D<0_before_packing"] += D < 0
        if packing_obstruction(n, hist):
            continue
        counts["pass_necessary_packing"] += 1
        counts["D<0_after_packing"] += D < 0
        counts["D=0_after_packing"] += D == 0
        counts["nonpositive_coefficient_after_packing"] += min(g) <= 0
        best = min(best, (D, hist, g)) if best is not None else (D, hist, g)
        if D < 0:
            pending.append((hist, g, D))
    print("counts", dict(counts), "minimum after packing (D,hist,gamma)", best)
    print("pending realization:", len(pending), pending[:30])

    if n == 11:
        # Projective points and line normals: first nonzero coordinate is 1.
        pg = [v for v in product(range(3), repeat=3)
              if next((a for a in v if a), 0) == 1]
        points = pg[2:]
        lines = [sum(1 << i for i, p in enumerate(points)
                     if sum(a*b for a, b in zip(v, p)) % 3 == 0) for v in pg]
        assert Counter(L.bit_count() for L in lines) == {2: 1, 3: 6, 4: 6}
        H, g = dual_chow(n, [L for L in lines if L.bit_count() >= 3])
        assert g == predict(base, corrections, (6, 6, 0, 0, 0, 0, 0, 0))
        print("PG(2,3) minus two points: dual H*, gamma, discriminant",
              H, g, discriminant(g))
```

```python
from collections import Counter
from itertools import combinations
from math import gcd

def bits(xs):
    return sum(1 << x for x in xs)

def points(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def submasks(m):
    h = m
    while True:
        yield h
        if not h:
            return
        h = (h - 1) & m

def experiment(q, L):
    n = q*q + q + 1
    full = (1 << n) - 1
    units = [u for u in range(1, n) if gcd(u, n) == 1]

    def rot(m, s):
        return ((m << s) | (m >> (n-s))) & full

    def affine_images(m):
        for u in units:
            d = bits((u*x) % n for x in points(m))
            for s in range(n):
                yield rot(d, s)

    # Check that choosing this one Singer line loses no cyclic difference sets.
    lines = set(affine_images(bits(L)))
    for tail in combinations(range(1, n), q):
        D = (0,) + tail
        if len({(i-j) % n for i in D for j in D if i != j}) == n-1:
            assert bits(D) in lines

    classes = {}
    for a in range(1, n):
        C = bits(L) | rot(bits(L), a)
        classes.setdefault(min(affine_images(C)), []).append(a)

    for shifts in classes.values():
        a = shifts[0]
        C = bits(L) | rot(bits(L), a)
        B = full ^ C
        T = [rot(C, s) for s in range(n)]
        canonical = 1 << C.bit_count()
        holes = {h for x, y in combinations(T, 2) for h in submasks(x & y)}
        W = {h: bits(s for s, t in enumerate(T) if h & ~t == 0) for h in holes}
        w = Counter(W.values())
        assert all(m.bit_count() >= 2 for m in w)
        seeds = [m for m in sorted(w) if m == min(rot(m, s) for s in range(n))]
        best = max(([m for m in w if m & (1 << s)] for s in range(n)),
                   key=lambda Q: sum(w[m] for m in Q))
        lower = sum(w[m] for m in best)
        raw_upper = upper = 0

        for seed in seeds:
            # Rotate a smallest selected mask to this seed.
            r = seed.bit_count()
            P = [m for m in w if m != seed and m & seed and m.bit_count() >= r]
            raw = w[seed] + sum(w[m] for m in P)
            raw_upper = max(raw_upper, raw)
            ub = raw
            for key in (lambda m: (-w[m], -m.bit_count(), m),
                        lambda m: (-m.bit_count(), -w[m], m)):
                Q = [seed]
                unions, maxima = [], []
                for m in sorted(P, key=key):
                    if all(m & t for t in Q):
                        Q.append(m)
                    # Pairwise disjoint masks form a color class:
                    # a clique takes at most its maximum weight.
                    for j, u in enumerate(unions):
                        if not (u & m):
                            unions[j] |= m
                            maxima[j] = max(maxima[j], w[m])
                            break
                    else:
                        unions.append(m)
                        maxima.append(w[m])
                lb = sum(w[m] for m in Q)
                if lb > lower:
                    lower, best = lb, Q
                ub = min(ub, w[seed] + sum(maxima))
            upper = max(upper, ub)

        assert lower <= upper
        print("q", q, "L", L, "a", a, "equivalent shifts", shifts,
              "B", list(points(B)), "canonical", canonical,
              "multi-holes", len(holes), "masks", len(w), "seed orbits", len(seeds),
              "raw upper", raw_upper, "multi-clique bounds", (lower, upper),
              "full optimum bounds", (max(canonical, lower), max(canonical, upper)),
              flush=True)
        if lower > canonical:
            selected = set(best)
            F = [full ^ h for h, m in W.items() if m in selected]
            translates = [rot(B, s) for s in range(n)]
            assert len(set(F)) == lower
            assert all(any(t & ~(x & y) == 0 for t in translates)
                       for i, x in enumerate(F) for y in F[i:])
            print("COUNTEREXAMPLE: selected integer witness masks", sorted(selected),
                  "verified unordered pairs including diagonal", lower*(lower+1)//2,
                  flush=True)

experiment(3, (0, 1, 3, 9))
experiment(4, (0, 1, 4, 14, 16))
```

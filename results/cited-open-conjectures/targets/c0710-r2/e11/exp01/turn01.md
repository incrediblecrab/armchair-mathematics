```python
from bisect import bisect_right
from itertools import combinations, product
from math import gcd, isqrt, prod

def iroot(x, d):
    lo, hi = 0, 1 << ((x.bit_length() + d - 1) // d)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**d <= x:
            lo = mid
        else:
            hi = mid
    assert lo**d <= x < (lo + 1)**d
    return lo

def factorizations(B):
    spf = list(range(B + 1))
    for p in range(2, isqrt(B) + 1):
        if spf[p] == p:
            for j in range(p*p, B + 1, p):
                if spf[j] == j:
                    spf[j] = p
    F = [()] * (B + 1)
    for j in range(2, B + 1):
        p, x, e = spf[j], j, 0
        while x % p == 0:
            x //= p
            e += 1
        F[j] = ((p, e),) + F[x]
    return F

def side(raw, multiplier_factors, sizes, allowed, limits):
    # Return, by number of coordinates, each divisor product and all its gaps.
    out = {}
    extra = [(p, 2*e) for p, e in multiplier_factors if p in allowed]
    for g, base in raw:
        if len(base) + len(extra) < sizes[0]:
            continue
        E = base
        if extra:
            E = base.copy()
            for p, e in extra:
                E[p] = E.get(p, 0) + e
        groups = []
        for p, e in E.items():
            first, weights = allowed[p]
            if e >= first:
                groups.append(weights[:e-first+1])
        for r in sizes:
            if r > len(groups):
                break
            for selection in combinations(groups, r):
                for weights in product(*selection):
                    v = prod(weights)
                    if v <= limits[r]:
                        out.setdefault(r, {}).setdefault(v, []).append(g)
    return out

def root_pairs(q, U, gaps):
    for g in gaps:
        V, rem = divmod(g*q, U)
        if rem or (U + V) % 2:
            continue
        x, y = abs(U - V)//2, (U + V)//2
        if x and gcd(x, q) == 1:
            assert y*y - x*x == g*q
            yield g, x*x, U < V  # True iff U is the positive-root difference

def square(x):
    return x >= 0 and isqrt(x)**2 == x

def search(H, k, d, exponent):
    cap = iroot(H**d * (2*H)**exponent, d)
    tmax = iroot(cap, 9)
    F = factorizations(3*H*tmax)
    pp = [v for v in range(2, 2*H*tmax + 1) if len(F[v]) == 1]
    divs = [tuple(n for n in range(1, s+1) if s % n == 0)
            for s in range(2*H + 1)]
    benchmark = [i for i in range(H+1) if square(1 + 24*i)]
    assert len(benchmark) == k-1
    print("N, k, floor(P cap), tmax, benchmark:",
          H+1, k, cap, tmax, benchmark, flush=True)

    seeds = set()
    total_splits = total_joint = 0
    for t in [1] + pp[:bisect_right(pp, tmax)]:
        pt = 2 if t == 1 else F[t][0][0]
        splits = joint = 0
        for kap in ((1, 2) if t == 1 else (1,)):
            for wi in range(bisect_right(pp, t), bisect_right(pp, 2*H*t//kap)):
                w = pp[wi]
                pw = F[w][0][0]
                if pw == pt:
                    continue
                choices = {}
                for v in pp[bisect_right(pp, t):wi]:
                    p, e = F[v][0]
                    if p != pt and p != pw:
                        choices.setdefault(p, []).append(v)
                if len(choices) < 7:
                    continue
                prefix = [1]
                for vals in list(choices.values())[:7]:
                    prefix.append(prefix[-1] * vals[0])
                budget = cap // (w*t)
                if prefix[7] > budget:
                    continue
                allowed = {p: (F[vals[0]][0][1], tuple(vals))
                           for p, vals in choices.items()}
                limits = [budget // prefix[7-r] for r in range(8)]

                for s in range(1, 2*H*t//(kap*w) + 1):
                    J = kap*s*w
                    raw = []
                    for g in range(1, H+1):
                        z = t*g
                        if z == J:
                            continue
                        E = {}
                        for p, e in F[abs(z-J)] + F[z+J]:
                            if p in allowed:
                                E[p] = E.get(p, 0) + e
                        raw.append((g, E))

                    # The seven middle coordinates split 4+3 or more unevenly.
                    # Name the longer side A. Both pairs can be reconstructed
                    # without assuming which of U and V is a root difference.
                    for n in divs[s]:
                        m = s//n
                        As = side(raw, F[n], (4, 5, 6, 7), allowed, limits)
                        if not As:
                            continue
                        Cs = side(raw, F[m], sorted(7-r for r in As),
                                  allowed, limits)
                        for r, aa in As.items():
                            cc = Cs.get(7-r, {})
                            for A, gs in aa.items():
                                clim = budget//A
                                for C, hs in cc.items():
                                    if C > clim or gcd(A, C) != 1:
                                        continue
                                    splits += 1
                                    P = w*A*C*t
                                    b = 2 if t == 1 or P % 2 == 0 else 1
                                    q = b*b*P//kap
                                    U, V = m*b*w*A, n*b*w*C
                                    left = list(root_pairs(q, U, gs))
                                    if not left:
                                        continue
                                    for h, bh, vdiff in root_pairs(q, V, hs):
                                        for g, ag, udiff in left:
                                            if not (udiff or vdiff):
                                                continue
                                            j, rem = divmod(bh-ag, q)
                                            if rem:
                                                continue
                                            low, high = min(0, j), max(g, j+h)
                                            if high-low <= H:
                                                joint += 1
                                                seeds.add((q, ag+low*q, high-low))
        total_splits += splits
        total_joint += joint
        print("  t, oriented splits, joint occurrences:", t, splits, joint,
              flush=True)

    best = 0
    witness = None
    wins = {}
    windows = 0
    for q, a0, span in sorted(seeds):
        hits = [j for j in range(span-H, H+1) if square(a0+j*q)]
        for start in range(span-H, 1):
            windows += 1
            indices = tuple(j-start for j in hits if start <= j <= start+H)
            a = a0 + start*q
            if len(indices) > best:
                best = len(indices)
                witness = (H+1, q, a, indices)
            if len(indices) >= k:
                wins[q, a] = indices

    print("N, splits, joint occurrences, distinct endpoint seeds, containing "
          "windows with multiplicity:", H+1, total_splits, total_joint,
          len(seeds), windows)
    print("best joint-seed count and witness:", best if seeds else None, witness)
    print("winning progressions:", len(wins))
    if wins:
        q, a = min(wins)
        print("COUNTEREXAMPLE (N,q,a), all winning indices:",
              (H+1, q, a), wins[q, a])
    print(flush=True)

search(56, 13, 3, 16)
search(69, 14, 4, 19)
```

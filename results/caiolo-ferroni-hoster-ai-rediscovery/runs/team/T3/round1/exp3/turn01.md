```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb
import numpy as np
import sympy as sp

x = sp.symbols("x")
A, B, C, D = 3, 12, 48, 192
nonbases = {A | B, A | C, A | D, B | C, B | D}
nr = [min(4, m.bit_count()) - int(m in nonbases) for m in range(256)]
bits = [1 << i for i in range(8)]
cl = [sum(b for b in bits if nr[m | b] == nr[m]) for m in range(256)]
marks = {"AC": (1, 16), "CD": (16, 64)}
e = 4  # first B point
blocks = [(s, n) for s in (2, 3, 4) for n in (s, 2*s, 64)]

@lru_cache(None)
def flat_types(mark, s, t, minor):
    p, q = marks[mark]
    free = [b for b in bits if b not in (p, q) and (minor == "M" or b != e)]
    fixed = e if minor == "con" else 0
    shape = (1 << len(free), s+1, t+1)
    rk = np.full(shape, -1, dtype=int)
    for S in range(shape[0]):
        core = fixed | sum(b for h, b in enumerate(free) if S >> h & 1)
        missing = sum(free) & ~core
        for i, j in product(range(s+1), range(t+1)):
            # Index s (respectively t) means the whole block, not occupancy s.
            m = core | (p if i == s else 0) | (q if j == t else 0)
            forbidden = missing | (p if i == s-1 else 0) | (q if j == t-1 else 0)
            if not (cl[m] & forbidden):
                rk[S, i, j] = nr[m] - nr[fixed] + i + j - (i == s) - (j == t)
    R = int(rk[-1, -1, -1])
    assert R == 2+s+t-(minor == "con")
    idx = [np.nonzero(rk == h) for h in range(R+1)]
    assert len(idx[0][0]) == len(idx[R][0]) == 1
    return shape, idx

def subflat_sums(v, n, m):
    # Boolean subset zeta transform, then the two binomial transforms.
    step = 1
    while step < v.shape[0]:
        w = v.reshape(-1, 2, step, *v.shape[1:])
        w[:, 1] += w[:, 0]
        step *= 2
    for axis, full in ((1, n), (2, m)):
        w = np.moveaxis(v, axis, 0)
        for j in range(len(w)-1, 0, -1):
            actual = full if j == len(w)-1 else j
            for k in range(j):
                w[j] += comb(actual, k) * w[k]

def dual(mark, u, v, minor):
    (s, n), (t, m) = u, v
    shape, idx = flat_types(mark, s, t, minor)
    R = len(idx)-1
    f = [np.zeros((len(z[0]), h+1), dtype=object) for h, z in enumerate(idx)]
    f[0][0, 0] = 1
    xH = np.zeros(R+1, dtype=object)
    for h in range(R+1):
        a = np.zeros(shape + (h+1,), dtype=object)
        a[idx[h]] = f[h]
        subflat_sums(a, n, m)
        xH[:h+1] += (-1)**(R-h) * a[-1, -1, -1]  # Prop. 4.7
        for l in range(h+1, R+1):
            z = a[idx[l]]
            if (l-h) % 2 == 0:
                z = -z
            for shift in range(l-h+1):  # Prop. 4.6
                f[l][:, shift:shift+h+1] += z
    H = tuple(map(int, xH[1:]))
    assert xH[0] == 0 and H == H[::-1] and min(H) > 0
    return H

def poly(h):
    return sp.Poly.from_list(h[::-1], x, domain=sp.ZZ)

def variations(seq):
    s = [int(sp.sign(a)) for a in seq if a]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(P):
    S = P.sqf_part().to_field()
    chain = S.sturm()
    left = variations([(-1)**int(f.degree()) * f.LC() for f in chain])
    right = variations([f.TC() for f in chain])
    return int(S.degree()), left, right

def main():
    H = {}
    counts = Counter()
    failures = []
    for mark, u, v in product(marks, blocks, blocks):
        h = H[mark, u, v] = dual(mark, u, v, "M")
        P = poly(h)
        d, L, R = sturm(P)
        counts[len(h), d, L-R] += 1
        if L-R != d:
            failures.append((mark, u, v, h, d, L, R))
    print("PRIMARY (rank, square-free degree, distinct negative roots):",
          sorted(counts.items()), flush=True)
    print("FAILURES", failures, flush=True)
    if failures:
        return
    comparisons = Counter()
    for u, v in product(blocks, repeat=2):
        delta = [b-a for a, b in zip(H["AC", u, v], H["CD", u, v])]
        comparisons["equal" if not any(delta) else "CD>=AC" if min(delta) >= 0
                    else "AC>=CD" if max(delta) <= 0 else "mixed"] += 1
    print("Coefficientwise marking comparisons:", dict(comparisons))
    for u, v in [((2, 2), (2, 2)), ((2, 2), (4, 64)), ((4, 64), (2, 2))]:
        for mark in marks:
            print("H ascending", mark, u, v, H[mark, u, v])

    passed = Counter()
    failed = []
    # Also look for rational separators that work across the whole rank group.
    boxes = defaultdict(list)
    for mark, u, v in product(marks, blocks, blocks):
        h = H[mark, u, v]
        hp = dual(mark, u, v, "del")
        hc = dual(mark, u, v, "con")
        hq = tuple(a+b for a, b in zip((0,)+hc, hc+(0,)))
        assert len(h) == len(hp) == len(hq) and h[0] == hp[0]+hq[0]
        polys = [poly(a).as_expr() for a in (h, hp, hq)]
        iso = sp.polys.polytools.intervals(polys, strict=True, eps=sp.Rational(1, 1000))
        rootids = [[i for i, (_, mult) in enumerate(iso)
                    for _ in range(mult.get(j, 0))] for j in range(3)]
        d = len(h)-1
        if any(len(z) != d for z in rootids):
            failed.append((mark, u, v, "nonreal summand", hp, hq, iso))
            continue
        a, b = rootids[1:]
        bad = [i+1 for i in range(d-1) if max(a[i], b[i]) > min(a[i+1], b[i+1])]
        if bad:
            failed.append((mark, u, v, bad, hp, hq, iso))
        else:
            passed[len(h)] += 1
        for z in rootids:
            boxes[len(h)].append([iso[i][0] for i in z])
    print("SECONDARY common-interlacer passes by rank", sorted(passed.items()),
          "failures", len(failed), flush=True)
    if failed:
        print("First obstruction:", failed[0])
    for rank, rows in sorted(boxes.items()):
        sep = []
        for i in range(rank-2):
            lo = max(z[i][1] for z in rows)
            hi = min(z[i+1][0] for z in rows)
            if lo > hi:
                sep.append(None)
            else:
                for den in range(1, 1001):
                    num = sp.ceiling(lo*den)
                    if num <= hi*den:
                        sep.append(sp.Rational(num, den))
                        break
                else:
                    sep.append((lo+hi)/2)
        print("Rank-wide separators for H, deletion, weighted contraction:", rank, sep)

main()
```

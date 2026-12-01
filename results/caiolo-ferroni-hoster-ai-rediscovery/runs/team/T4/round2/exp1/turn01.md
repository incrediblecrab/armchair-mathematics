```python
from functools import cache
from fractions import Fraction
from itertools import combinations, product
from math import comb
import numpy as np
import sympy as sp

@cache
def gauss(n, k, q):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gauss(n-1, k-1, q) + q**k * gauss(n-1, k, q)

def ambient(n, q, D):
    # Index all RREFs by pivot set, then by the base-q digits of the free cells.
    prev = {(): (0, [], [], [])}
    covers, atoms = [None], []
    for d in range(1, D+1):
        C = np.empty((gauss(n, d, q), gauss(d, 1, q)), dtype=np.int32)
        meta, offset = {}, 0
        for P in combinations(range(n), d):
            cells = [(i, s) for i in range(d) for s in range(P[i]+1, n) if s not in P]
            rows = [i for i, s in cells]
            cols = [s for i, s in cells]
            powers = np.array([q**i for i in range(len(cells))], dtype=np.int32)
            m = q**len(cells)
            U = np.zeros((m, d, n), dtype=np.int16)
            U[:, range(d), P] = 1
            if cells:
                U[:, rows, cols] = (np.arange(m)[:, None] // powers) % q
            if d == 1:
                atoms.append(U[:, 0, :].copy())
            meta[P] = offset, rows, cols, powers
            col = 0
            for j in range(d):
                # Compose the ambient RREF with each hyperplane RREF missing pivot j.
                Q = P[:j] + P[j+1:]
                base, rr, cc, ww = prev[Q]
                T = np.delete(U, j, axis=1)
                for coeff in product(range(q), repeat=j):
                    if j:
                        v = np.array(coeff, dtype=np.int16)[None, :, None]
                        T[:, :j, :] = (U[:, :j, :] + v * U[:, j:j+1, :]) % q
                    ids = base + (T[:, rr, cc].astype(np.int32) @ ww if rr else 0)
                    C[offset:offset+m, col] = ids
                    col += 1
            assert col == C.shape[1]
            offset += m
        assert offset == len(C)
        covers.append(C)
        prev = meta
    return covers, np.concatenate(atoms)

def rank_totals(covers, atoms, dims, q, closed):
    A, B, _ = dims
    in_BC = ~atoms[:, :A].any(axis=1)
    in_CA = ~atoms[:, A:A+B].any(axis=1)
    in_AB = ~atoms[:, A+B:].any(axis=1)
    chosen = in_BC | in_CA | (closed & in_AB)
    points = chosen.astype(np.int64)
    sub = [np.ones((1, 1), dtype=np.int64)]
    totals, counts = [[1]], [1]
    for d, C in enumerate(covers[1:], 1):
        if d == 1:
            keep = chosen
        else:
            hpts = points[C]
            raw = hpts.sum(axis=1)
            divisor = gauss(d-1, 1, q)
            assert not (raw % divisor).any()
            points = raw // divisor
            # The selected intersections span W iff no hyperplane contains all their points.
            keep = points > hpts.max(axis=1)
        counts.append(int(keep.sum()))
        f = np.zeros((len(C), d+1), dtype=np.int64)
        new = []
        for k, prev in enumerate(sub):
            # Sum F*(0,X) over all retained k-spaces X in W. Each occurs in
            # [d-k choose 1]_q ambient hyperplanes of W, retained or not.
            assert int(np.abs(prev).max()) * C.shape[1] < 2**62
            raw = prev[C].sum(axis=1)
            divisor = gauss(d-k, 1, q)
            assert not (raw % divisor).any()
            s = raw // divisor
            new.append(s)
            gap = d-k
            assert int(np.abs(s).max()) * (d+1)**2 < 2**62
            for shift in range(gap+1):
                f[:, shift:shift+k+1] += (-1)**(gap+1) * s
        f[~keep] = 0
        assert np.array_equal(f, f[:, ::-1])
        assert int(np.abs(f).max()) * len(f) < 2**62
        totals.append(list(map(int, f.sum(axis=0))))
        sub = new + [f]
    return totals, counts

def top(totals, R):
    f = [0]*(R+1)
    for k, s in enumerate(totals[:R]):
        gap = R-k
        for i, z in enumerate(s):
            for j in range(gap+1):
                f[i+j] -= (-1)**gap * z
    h = f.copy()
    for k, s in enumerate(totals[:R]):
        gap = R-k
        for i, z in enumerate(s):
            h[i+gap] += (-1)**gap * z
    assert h.pop() == 0 and h == h[::-1]
    rem, G = h.copy(), []
    for j in range((R-1)//2+1):
        G.append(rem[j])
        for i in range(R-2*j):
            rem[i+j] -= G[-1]*comb(R-1-2*j, i)
    assert not any(rem)
    return tuple(h), tuple(G)

def independent_control(dims, q, R):
    # Count flags by pairs of component flats with common trace in C;
    # then use flag h-inversion and Theorem 4.9, independently of F*.
    @cache
    def flags(a, b, c, ranks):
        if not ranks:
            return 1
        k = ranks[-1]
        total = 0
        for i in range(a+1):
            for j in range(b+1):
                z = k-i-j
                if 0 <= z <= c:
                    mult = (gauss(a, i, q)*gauss(b, j, q)*gauss(c, z, q)
                            * q**((i+j)*(c-z)))
                    total += mult * flags(i, j, z, ranks[:-1])
        return total
    N = 1 << (R-1)
    beta = [flags(*dims, tuple(i+1 for i in range(R-1) if m >> i & 1))
            for m in range(N)]
    for i in range(R-1):
        for m in range(N):
            if m >> i & 1:
                beta[m] -= beta[m ^ (1 << i)]
    G = [0]*((R-1)//2+1)
    for m in range(N//2):
        if not (m & (m >> 1)):
            G[m.bit_count()] += beta[(N-1) ^ m]
    return tuple(G)

x = sp.symbols("x")
for n, q, jobs in [
    (3, 2, [((1,1,1), (3,))]),
    (6, 2, [((1,2,3), (5,))]),
    (6, 3, [((1,2,3), (5,))]),
    (7, 2, [((1,2,4), (5,6)), ((2,2,3), (5,6))]),
]:
    covers, atoms = ambient(n, q, max(max(rs) for _, rs in jobs)-1)
    for dims, rs in jobs:
        ratios = {}
        for closed in [False, True]:
            totals, counts = rank_totals(covers, atoms, dims, q, closed)
            label = "closed" if closed else "control"
            for R in rs:
                H, G = top(totals, R)
                if not closed:
                    assert G == independent_control(dims, q, R)
                if n == 3:
                    if closed:
                        assert H == (6,18,6)
                        print("K4 check:", H, flush=True)
                    continue
                a, b, c = G
                delta = b*b-4*a*c
                ratio = Fraction(delta, b*b)
                ratios[R, closed] = ratio
                p = sp.Poly.from_list(H[::-1], x).sqf_part()
                roots = (p.degree(), p.count_roots(-sp.oo, 0), p.count_roots(0, sp.oo))
                print(dims, q, R, label, "proper flats", counts[:R], "H", H,
                      "G", G, "delta", delta, "ratio", ratio, "approx", float(ratio),
                      "(sqf degree, negative, positive)", roots, flush=True)
        for R in rs:
            if n != 3:
                diff = ratios[R, True] - ratios[R, False]
                print("closed minus control", dims, q, R, diff, float(diff), flush=True)
```

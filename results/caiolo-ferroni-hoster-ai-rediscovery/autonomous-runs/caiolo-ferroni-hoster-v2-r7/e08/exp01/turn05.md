```python
from array import array
from fractions import Fraction
from time import monotonic
import numpy as np
import sympy as sp

def tensor(a, b):
    return (b if a & 1 else 0) ^ (b << 2 if a & 2 else 0)

def columns(labels):
    out = list(range(1, 16))
    for i, label in enumerate(labels):
        a, b = divmod(label // 2, 3)
        A = {tensor(a + 1, j) for j in range(4)}
        B = {tensor(j, b + 1) for j in range(4)}
        S = {v ^ w for v in A for w in B}
        shift = next(v for v in range(16) if v not in S) if label & 1 else 0
        q = 1 << (5 + i)
        out.extend(q ^ v for v in sorted(A))
        out.extend(q ^ 16 ^ shift ^ v for v in sorted(B))
    assert len(set(out)) == len(out)
    return out

def direct(labels):
    start = monotonic()
    E = columns(labels)
    r = len(labels) + 5
    d = (r - 1) // 2
    assert len(E)**r < 2**64
    normals = [sum(1 << v for v in range(1 << r) if (v & e).bit_count() % 2 == 0)
               for e in E]
    # The key of F is its complete orthogonal subspace. Intersecting with
    # e^perp closes F+e. Its first generating e is the minimum cover label.
    level = [(1 << (1 << r)) - 1]
    sizes = [1]
    cover_counts = []
    prev = None
    for k in range(r):
        ids = {}
        edges = [(array('I'), array('I')) for e in E]
        for i, U in enumerate(level):
            seen = set()
            for l, H in enumerate(normals):
                T = U & H
                if T == U or T in seen:
                    continue
                seen.add(T)
                j = ids.setdefault(T, len(ids))
                edges[l][0].append(i)
                edges[l][1].append(j)
        level = list(ids)
        assert all(T.bit_count() == 1 << (r-k-1) for T in level)
        sizes.append(len(level))
        cover_counts.append(sum(len(src) for src, _ in edges))
        del ids
        more = []
        if k:
            # At a flat, prefix sums over incoming cover labels distinguish
            # ascents from descents of the next label. Store separate states
            # for a previous ascent (A) or no previous ascent (D).
            preD = np.zeros_like(total)
            preAll = np.zeros_like(total)
        nxt = np.zeros((len(level), d+1), dtype=np.uint64)
        for l, (src, dst) in enumerate(edges):
            src = np.frombuffer(src, dtype=np.uint32)
            dst = np.frombuffer(dst, dtype=np.uint32)
            if k:
                last, D0, A0 = prev[l]
                # Equality cannot occur along consecutive covers: a label
                # already added is never added again.
                D = total[src] - preAll[src]
                A = np.zeros_like(D)
                A[:, 1:] = preD[src, :-1]
                np.add.at(preD, last, D0)
                np.add.at(preAll, last, D0+A0)
            else:
                D = np.zeros((len(src), d+1), dtype=np.uint64)
                D[:, 0] = 1
                A = np.zeros_like(D)
            # Theorem 4.9 requires the last comparison to be a descent.
            np.add.at(nxt, dst, D if k+1 == r else D+A)
            more.append((dst,D,A))
        total, prev = nxt, more
    assert level == [1]
    g = tuple(map(int, total[0]))
    t = sp.Symbol("t")
    P = sp.Poly.from_list(g[::-1], t)
    Q = P.sqf_part()
    roots = Q.count_roots(-sp.oo, 0)
    print("labels", labels, "flats by rank", sizes, "covers", sum(cover_counts),
          "EL gamma", g, "square-free degree and negative roots", (Q.degree(), roots),
          "g2^2/(g1*g3)", Fraction(g[2]**2, g[1]*g[3]),
          "seconds", round(monotonic()-start,1), flush=True)
    return g

assert direct((0,0,0,0)) == (1433600,116005032,965488930,1318909746,164501206)
g = direct((0,1,8,9))
assert Fraction(g[2]**2, g[1]*g[3]) == Fraction(1717371482674761,284664067221272)
```

```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import gcd
from tempfile import NamedTemporaryFile
import hashlib
import json
import numpy as np


def exact(a, b):
    v, rem = divmod(a, b)
    assert rem == 0, (a, b)
    return v


class Geometry:
    # A type is (total vector dimension, radical dimension, determinant bit).
    def __init__(self, q):
        self.q = q
        self.squares = {i*i % q for i in range(1, q)}
        self.ns = next(i for i in range(1, q) if i not in self.squares)
        self.minus = int(q-1 not in self.squares)

    def lines(self, m):
        return (self.q**m - 1) // (self.q - 1)

    @cache
    def norms(self, n, c):
        q = self.q
        if n == 0:
            assert c == 0
            return (1,) + (0,)*(q-1)
        old = self.norms(n-1, 0)
        a = self.ns if c else 1
        z = [0]*q
        for t in range(q):
            for i, count in enumerate(old):
                z[(i+a*t*t) % q] += count
        return tuple(z)

    @cache
    def hyperplanes(self, W):
        m, a, c = W
        n, q = m-a, self.q
        h = Counter()
        if a:
            h[m-1, a-1, c] += q**n * self.lines(a)
        if n:
            z = self.norms(n, c)
            if z[0] > 1:
                h[m-1, a+1, c ^ self.minus] += exact(z[0]-1, q-1)
            for bit in (0, 1):
                count = sum(z[i] for i in range(1, q)
                            if int(i not in self.squares) == bit)
                if count:
                    h[m-1, a, c ^ bit] += exact(count, q-1)
        assert sum(h.values()) == self.lines(m)
        return h

    @cache
    def lower(self, W):
        walks = Counter({W: 1})
        row = dict(walks)
        flags = 1
        for d in range(1, W[0]+1):
            nxt = Counter()
            for T, mult in walks.items():
                for U, count in self.hyperplanes(T).items():
                    nxt[U] += mult*count
            walks = nxt
            flags *= self.lines(d)
            row.update({U: exact(count, flags) for U, count in walks.items()})
        return row

    def spanned(self, W):
        m, a, c = W
        return m == a or self.norms(m-a, c)[0] > 1

    @cache
    def flats(self, W):
        return {U: count for U, count in self.lower(W).items() if self.spanned(U)}

    @cache
    def augmented(self, W):
        m = W[0]
        if not m:
            return (1,)
        f = [0]*(m+1)
        for U, count in self.flats(W).items():
            d = m-U[0]
            if d:
                w = count if d % 2 else -count
                for i, coeff in enumerate(self.augmented(U)):
                    for j in range(d+1):
                        f[i+j] += w*coeff
        assert f == f[::-1]
        return tuple(f)

    @cache
    def mobius(self, W):
        if not W[0]:
            return 1
        return -sum(count*self.mobius(U) for U, count in self.flats(W).items()
                    if U != W)

    def chow(self, W):
        m = W[0]
        h = [0]*(m+1)
        for U, count in self.flats(W).items():
            d = m-U[0]
            for i, coeff in enumerate(self.augmented(U)):
                h[d+i] += (-1)**d * count * coeff
        assert h.pop() == 0
        assert h == h[::-1] and h[0] == (-1)**m*self.mobius(W) > 0
        return h


# Independent incidence audit over F_3. Enumerate RREF subspaces. In each
# subspace list its actual isotropic points, and test whether a nonzero
# linear functional vanishes on all of them.
@cache
def points3(k):
    return np.array([(0,)*i + (1,) + tail for i in range(k)
                     for tail in product(range(3), repeat=k-i-1)], dtype=np.int16)


def diag3(W):
    k, a, c = W
    g = np.ones(k, dtype=np.int16)
    g[:a] = 0
    if c:
        g[-1] = 2
    return g


@cache
def profiles3(k):
    C = points3(k)
    lookup = {}
    for a in range(k+1):
        for c in range(1 + int(a < k)):
            U = (k, a, c)
            norms = ((C*C) @ diag3(U)) % 3
            key = (int(sum(norms == 0)), int(sum(norms == 1)))
            assert key not in lookup
            lookup[key] = U
    return lookup


def direct3(W):
    m = W[0]
    allrow = Counter({(0, 0, 0): 1})
    flatrow = allrow.copy()
    for k in range(1, m+1):
        C = points3(k)
        separates = ((C @ C.T) % 3 != 0).astype(np.int16)
        labels = profiles3(k)
        for piv in combinations(range(m), k):
            free = [(i, j) for i in range(k) for j in range(piv[i]+1, m)
                    if j not in piv]
            size = 3**len(free)
            for start in range(0, size, 256):
                t = np.arange(start, min(start+256, size), dtype=np.int32)
                A = np.zeros((len(t), k, m), dtype=np.int16)
                A[:, range(k), list(piv)] = 1
                for i, j in free:
                    A[:, i, j] = t % 3
                    t //= 3
                vectors = (C @ A) % 3
                norms = ((vectors*vectors) @ diag3(W)) % 3
                iso = norms == 0
                spans = ((iso.astype(np.int16) @ separates) > 0).all(axis=1)
                for z, s, ok in zip(iso.sum(axis=1).tolist(),
                                    (norms == 1).sum(axis=1).tolist(), spans):
                    U = labels[z, s]
                    allrow[U] += 1
                    if ok:
                        flatrow[U] += 1
    return allrow, flatrow


G3 = Geometry(3)
tops = [(6, 0, 0), (6, 0, 1)]
parents = set().union(*(G3.lower(W) for W in tops))
for W in sorted(parents):
    ambient, flat = direct3(W)
    assert ambient == G3.lower(W), ("ambient", W)
    assert flat == G3.flats(W), ("flat", W)
    if W in tops:
        ranks = [sum(v for U, v in flat.items() if U[0] == k) for k in range(7)]
        sections = Counter()
        for U, count in flat.items():
            if U[0] == 5:
                C = points3(5)
                points = int(np.count_nonzero(((C*C) @ diag3(U)) % 3 == 0))
                sections[points] += count
        print("AUDIT delta, flat counts by rank, {points per coatom: coatoms}:",
              1+W[2], ranks, dict(sorted(sections.items())), flush=True)
print("All ambient and point-span incidence rows agree for", len(parents),
      "parent types at (6,3).", flush=True)


# Primitive integer Sturm chain: every remainder scaling is strictly positive.
def primitive(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    g = gcd(*p)
    return [v//g for v in p] if g > 1 else p


def remainder(a, b):
    a = list(a)
    while len(a) >= len(b):
        k = len(a)-len(b)
        g = gcd(a[-1], b[-1])
        mult = abs(b[-1])//g
        fac = (a[-1]//g) * (1 if b[-1] > 0 else -1)
        a = [mult*v for v in a]
        for j, v in enumerate(b):
            a[k+j] -= fac*v
        a = primitive(a)
    return a


def chain(p):
    seq = [primitive(p)]
    der = primitive([i*p[i] for i in range(1, len(p))])
    if der:
        seq.append(der)
        while True:
            rem = remainder(seq[-2], seq[-1])
            if not rem:
                break
            seq.append([-v for v in rem])
    return seq


def variations(signs):
    s = [v > 0 for v in signs if v]
    return sum(a != b for a, b in zip(s, s[1:]))


def certificate(h):
    seq = chain(h)
    g = seq[-1]
    if len(g) > 1:
        a = list(seq[0])
        b = [0]*(len(a)-len(g)+1)
        for k in reversed(range(len(b))):
            b[k] = exact(a[k+len(g)-1], g[-1])
            for j, v in enumerate(g):
                a[k+j] -= b[k]*v
        assert not any(a)
        seq = chain(b)
        assert len(seq[-1]) == 1
    return (len(seq[0])-1,
            variations(p[-1]*(-1)**(len(p)-1) for p in seq),
            variations(p[0] for p in seq))


# Quantify near-collisions by bounding the smallest consecutive root-magnitude
# ratio. All sign tests are on integers; reciprocity supplies the roots > 1.
def gap_bounds(h):
    n = len(h)-1
    p = h
    if n % 2:
        p = [h[0]]
        for v in h[1:-1]:
            p.append(v-p[-1])
        assert p[-1] == h[-1]

    def sign(i, d):
        z, den = p[-1], d
        for v in reversed(p[:-1]):
            z = -i*z + den*v
            den *= d
        return (z > 0) - (z < 0)

    d = 8
    while True:
        s = [sign(i, d) for i in range(d+1)]
        assert s[0] and s[-1]
        cells = [(i, i) for i in range(1, d) if not s[i]]
        cells += [(i, i+1) for i in range(d) if s[i]*s[i+1] < 0]
        if len(cells) == n//2:
            break
        d *= 2
    roots = []
    for lo, hi in sorted(cells):
        den, sl = d, s[lo]
        while lo != hi and den < 2**42:
            mid = lo+hi
            den *= 2
            lo, hi = 2*lo, 2*hi
            sm = sign(mid, den)
            if not sm:
                lo = hi = mid
            elif sm == sl:
                lo = mid
            else:
                hi = mid
        roots.append((Fraction(lo, den), Fraction(hi, den)))
    allroots = roots + ([(Fraction(1), Fraction(1))] if n % 2 else [])
    allroots += [(1/b, 1/a) for a, b in reversed(roots)]
    return (min(c/b for (a, b), (c, e) in zip(allroots, allroots[1:])),
            min(e/a for (a, b), (c, e) in zip(allroots, allroots[1:])))


records, gaps, hits = [], [], []
for q in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
    G = G3 if q == 3 else Geometry(q)
    for r in range(6, 15):
        pair = []
        for c, delta in enumerate((1, G.ns)):
            h = G.chow((r, 0, c))
            sf, vi, vz = certificate(h)
            key = (r, q, delta)
            records.append(dict(r=r, q=q, delta=delta, ascending=h,
                                squarefree_degree=sf, V_minus_infinity=vi, V_zero=vz))
            pair.append(h)
            if vi-vz < sf:
                hits.append(key)
                print("COUNTEREXAMPLE:", records[-1], flush=True)
            elif sf == r-1:
                lo, hi = gap_bounds(h)
                gaps.append((key, lo, hi))
            if (r, q) == (6, 3):
                print("AUDIT polynomial, square-free degree, variations:",
                      key, h, sf, (vi, vz), flush=True)
        if r % 2:
            assert pair[0] == pair[1]
    print("Completed q =", q, flush=True)

data = json.dumps(records, separators=(",", ":")).encode()
with NamedTemporaryFile(dir=".", prefix="quadric_certificates_", suffix=".json",
                        delete=False) as out:
    out.write(data)
print("Retained certificate file:", out.name, "SHA256:", hashlib.sha256(data).hexdigest())
print("Tested:", len(records), "distinct coefficient tuples:",
      len({tuple(v["ascending"]) for v in records}), "counterexamples:", hits)
for r in range(6, 15):
    summary = Counter((v["squarefree_degree"], v["V_minus_infinity"], v["V_zero"])
                      for v in records if v["r"] == r)
    print("rank", r, "{(square-free degree, V(-inf), V(0)): multiplicity}", dict(summary))
    rows = [v for v in gaps if v[0][0] == r]
    if rows:
        L, U = min(v[1] for v in rows), min(v[2] for v in rows)
        scale = 10**9
        print("  tightest consecutive ratio bounds / 10^9:",
              (L*scale).__floor__(), (U*scale).__ceil__(),
              "possible minimizers:", [key for key, lo, hi in rows if lo <= U])
```

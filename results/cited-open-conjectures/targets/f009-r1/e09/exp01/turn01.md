```python
from itertools import product, combinations, islice
from collections import Counter
from functools import cache
from math import gcd
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def word(v):
    return sum(a << i for i, a in enumerate(v))

def images(v):
    p = len(v)
    return {tuple(v[(a + d*i) % p] for i in range(p))
            for a in range(p) for d in (1, -1)}

@cache
def balanced(k, V):
    # Does the convex hull of these sign vectors contain zero?
    if not V:
        return False
    full = (1 << k) - 1
    vs = set(V)
    if any((full ^ v) in vs for v in V):
        return True
    if len(V) < 3 or any(len({(v >> i) & 1 for v in V}) == 1 for i in range(k)):
        return False

    # Exact phase-I simplex for sum(lambda)=1, sum(lambda*v_sign)=0.
    # Each equality row has its own positive integer scaling.
    n, m = len(V), k + 1
    rows = []
    for i in range(m):
        a = [1 if i == 0 else 2*((v >> (i-1)) & 1)-1 for v in V]
        rows.append(a + [int(i == j) for j in range(m)] + [int(i == 0)])
    obj = [sum(col) for col in zip(*rows)]
    for j in range(n, n+m):
        obj[j] -= 1
    basis = list(range(n, n+m))

    def eliminate(row, pivot, j):
        if not row[j]:
            return row
        a, b = pivot[j], row[j]
        out = [a*x-b*y for x, y in zip(row, pivot)]
        div = gcd(*out)
        return [x//div for x in out] if div > 1 else out

    while obj[-1]:
        j = next((j for j, a in enumerate(obj[:-1]) if a > 0), None)
        if j is None:
            return False
        h = None
        for i, row in enumerate(rows):
            if row[j] <= 0:
                continue
            if h is None:
                h = i
            else:
                cmp = row[-1]*rows[h][j] - rows[h][-1]*row[j]
                if cmp < 0 or (cmp == 0 and basis[i] < basis[h]):
                    h = i
        assert h is not None
        pivot = rows[h]
        obj = eliminate(obj, pivot, j)
        rows = [eliminate(row, pivot, j) if i != h else row
                for i, row in enumerate(rows)]
        basis[h] = j
        assert obj[-1] >= 0
    return True

class Count:
    def __init__(self, p):
        self.p = p
        self.top = (1 << p)-1
        self.binary = [tuple((x >> i) & 1 for i in range(p))
                       for x in range(1 << p)]
        self.refl = sum(1 << x for x, v in enumerate(self.binary) if v in
                        [tuple(v[-i % p] for i in range(p))])
        self.const = 1 | (1 << self.top)
        seen = set()
        self.orbs = []
        for x, v in enumerate(self.binary):
            if x not in seen:
                orb = {word(u) for u in images(v)}
                self.orbs.append((x, sum(1 << y for y in orb)))
                seen.update(orb)
        self.seed = sum(1 << j for j, (x, _) in enumerate(self.orbs)
                        if all(not (self.binary[x][i] and self.binary[x][i-1])
                               for i in range(p)))
        self.cells = []
        seen = set()
        for u in product(range(3), repeat=p):
            if u in seen:
                continue
            orb = images(u)
            seen.update(orb)
            wt = (len(orb), int(len(set(u)) == 1),
                  sum(all(v[i] == v[-i % p] for i in range(p)) for v in orb))
            free = [i for i in range(p) if u[i] == 1]
            base = sum(1 << i for i in range(p) if u[i] == 2)
            loc = tuple(base | sum(((j >> h) & 1) << i for h, i in enumerate(free))
                        for j in range(1 << len(free)))
            self.cells.append((len(free), loc, sum(1 << x for x in loc), wt))

    def selection(self, mask):
        return sum(self.orbs[j][1] for j in bits(mask))

    def rows(self, S):
        p = self.p
        n1 = tuple(2 + q.bit_count() for q in (S, S & self.const, S & self.refl))
        # H=conv(S,1/2). At levels -2,-1,0,1,2 the slices of 2P
        # are a point, H, 2H, H+1, a point, respectively.
        n2 = [2*x - 2 for x in n1]
        for k, loc, mask, wt in self.cells:
            if k != p:
                A = S & mask
                if not A or not balanced(k, tuple(i for i, x in enumerate(loc)
                                                   if (A >> x) & 1)):
                    continue
            for i in range(3):
                n2[i] += wt[i]
        # A nonconstant cyclic orbit spans the rational augmentation module;
        # its weight differs from p/2, so H is then full dimensional.
        if S & ~self.const:
            xi = (p+2, 2, 3)
        else:
            xi = (3 if S else 2,)*3
        sq = (xi[0], xi[1], xi[0])
        T = tuple(n2[i] - xi[i]*n1[i] + (xi[i]**2-sq[i])//2 for i in range(3))
        a, b, c = T
        nums = (a+(p-1)*b-p*c, a+(p-1)*b+p*c, 2*(a-b))
        assert all(x % (2*p) == 0 for x in nums)
        return n1, tuple(n2), T, tuple(x//(2*p) for x in nums)

def small_det(cols):
    if len(cols) == 2:
        a, b = cols
        return a[:,0]*b[:,1]-a[:,1]*b[:,0]
    a, b, c = cols
    return (a[:,0]*(b[:,1]*c[:,2]-b[:,2]*c[:,1])
            - a[:,1]*(b[:,0]*c[:,2]-b[:,2]*c[:,0])
            + a[:,2]*(b[:,0]*c[:,1]-b[:,1]*c[:,0]))

class Screen:
    def __init__(self, C):
        p = C.p
        k = (p+1)//2
        proj = [(2*v[0],) + tuple(2*(v[i]+v[-i]) for i in range(1,k))
                for v in C.binary]
        center = (1,) + (2,)*(k-1)
        pts = sorted(set(proj) | {center})
        self.center = 1 << pts.index(center)
        self.fibers = [sum(1 << x for x, a in enumerate(proj) if a == q)
                       for q in pts]
        U = np.array(pts, dtype=np.int64)
        # Universal exact hyperplanes through k affinely independent points.
        # Every facet of every full-dimensional selected projection occurs.
        planes = set()
        it = combinations(range(len(pts)), k)
        while chunk := list(islice(it, 8192)):
            V = U[np.array(chunk)]
            D = V[:,1:,:] - V[:,:1,:]
            a = np.stack([(-1)**i * small_det([D[:,:,j] for j in range(k) if j != i])
                          for i in range(k)], axis=1)
            f = np.column_stack((a, -(V[:,0,:]*a).sum(axis=1)))
            f = f[np.any(a != 0, axis=1)]
            if len(f):
                f //= np.gcd.reduce(np.abs(f), axis=1)[:,None]
                f *= np.sign(f[np.arange(len(f)), (f != 0).argmax(axis=1)])[:,None]
                planes.update(map(tuple, np.unique(f, axis=0).tolist()))
        self.planes = np.array(sorted(planes), dtype=np.int64)
        ev = self.planes[:,:-1] @ U.T + self.planes[:,-1:]
        powers = np.left_shift(np.uint64(1), np.arange(len(pts), dtype=np.uint64))
        self.pos = (ev > 0).astype(np.uint64) @ powers
        self.neg = (ev < 0).astype(np.uint64) @ powers
        self.eq = (ev == 0).astype(np.uint64) @ powers

    def audit(self, C, S, witness=False):
        if not S & ~C.const:
            return True, None
        p = C.p
        # A rotation-stable apex-free face has a constant exposing weight
        # after averaging. Its stabilizer is necessarily the entire D_p.
        d_bad = []
        for t in (1, -1):
            b = max(t*x.bit_count() for x in bits(S))
            F = [x for x in bits(S) if t*x.bit_count() == b]
            if 2*b > t*p and len(F) >= 3 and not any(x in (0,C.top) for x in F):
                d_bad.append((F, (t,)*p))

        # Average an exposer over s. Reflection-stable apex-free faces
        # correspond to projected faces excluding the projected midpoint.
        active = self.center
        fixed = heavy = 0
        for j, B in enumerate(self.fibers):
            q = S & B
            if q:
                active |= 1 << j
                if q & C.refl:
                    fixed |= 1 << j
                if q.bit_count() >= 3:
                    heavy |= 1 << j
        A = np.uint64(active)
        supports = ((self.pos & A) == 0) | ((self.neg & A) == 0)
        incident = self.eq & A
        possible = {int(x) for x in incident[supports]} - {0,active}
        facets = []
        for f in sorted(possible, key=int.bit_count, reverse=True):
            if not any((f & h) == f for h in facets):
                facets.append(f)
        faces = {active}
        for h in facets:
            faces.update({f & h for f in faces})
        # At least three distinct binary points are automatically noncollinear.
        bad = [f for f in faces if f and not f & (self.center | fixed)
               and (f & (f-1) or f & heavy)]
        if not (bad or d_bad):
            return True, None
        if not witness:
            return False, None
        if d_bad:
            return False, ("D", *d_bad[0])
        def lift(f):
            return list(bits(S & sum(self.fibers[j] for j in bits(f))))
        f = min(bad, key=lambda x: (len(lift(x)), lift(x)))
        normal = np.zeros((p+1)//2, dtype=np.int64)
        left = active
        while left != f:
            h = min((h for h in facets if (h & f) == f and (left & h) != left),
                    key=lambda h: (left & h).bit_count())
            ix = np.flatnonzero(supports & (incident == np.uint64(h)))
            i = min(ix, key=lambda i: sum(abs(self.planes[i,:-1])))
            normal += self.planes[i,:-1] * (1 if (self.pos[i] & A) == 0 else -1)
            left &= h
        w = tuple(int(normal[min(i,p-i)]) for i in range(p))
        F = lift(f)
        val = {x: sum(w[i]*C.binary[x][i] for i in range(p)) for x in bits(S)}
        b = max(val.values())
        assert F == [x for x in bits(S) if val[x] == b] and 2*b > sum(w)
        return False, ("s", F, w)

C5 = Count(5)
seed5 = C5.rows(C5.selection(C5.seed))
print("p=5 seed: N1,N2,T,(sign,trivial,each 2D) =", seed5, flush=True)
assert seed5[2] == (11,1,5)

for C in (C5, Count(7)):
    p, n = C.p, len(C.orbs)
    screen = Screen(C)
    masks = (range(1 << n) if p == 5 else
             [C.seed ^ sum(1 << i for i in edit) for k in range(4)
              for edit in combinations(range(n), k)])
    print("p, orbit reps, seed reps:", p, [x for x,_ in C.orbs],
          [C.orbs[j][0] for j in bits(C.seed)], flush=True)
    seedS = C.selection(C.seed)
    print("seed audit, rows:", screen.audit(C, seedS, True), C.rows(seedS), flush=True)
    by_dist = {}
    hist = Counter()
    neg_invalid = Counter()
    minimum = None
    for mask in masks:
        S = C.selection(mask)
        valid, _ = screen.audit(C, S)
        rows = C.rows(S)
        sign, triv, two = rows[-1]
        k = (mask ^ C.seed).bit_count()
        stat = by_dist.setdefault(k, [0,0,0,0])
        stat[0] += 1
        stat[1] += int(valid)
        stat[2] += int(sign < 0)
        stat[3] += int(valid and sign < 0)
        if valid:
            hist[sign] += 1
            if minimum is None or sign < minimum[0]:
                minimum = (sign, [C.orbs[j][0] for j in bits(mask)], rows)
            if min(sign,triv,two) < 0:
                print("CANDIDATE", p, [C.orbs[j][0] for j in bits(mask)], rows, flush=True)
        elif sign < 0:
            neg_invalid[sign] += 1
    print("edit distance -> [total, face-valid, sign-negative, both]:",
          sorted(by_dist.items()))
    print("face-valid sign histogram:", sorted(hist.items()))
    print("face-invalid negatives:", sorted(neg_invalid.items()))
    print("minimum valid example (multiplicity, reps, rows):", minimum, flush=True)
```

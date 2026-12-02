```python
from collections import Counter, defaultdict
from functools import cache
from math import comb, gcd, prod
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
K = 12
bits = 160
z = 1 << bits
digit = z - 1
# Even in rank 16, 2^rank times the number of complete ambient flags
# is < 2^(16+136). This bounds coefficient sums by Theorem 4.9.
classes = []
geoms = []

def submasks(mask):
    b = mask
    while True:
        yield b
        if not b:
            break
        b = (b - 1) & mask

class Geometry:
    def __init__(self, t):
        m = (1 << t) - 1
        self.full = full = (1 << m) - 1
        spaces = {0: (0,)}
        bases = [(0,)]
        for _ in range(t):
            nxt = []
            for v in bases:
                for a in range(1, m + 1):
                    if a not in v:
                        w = v + tuple(a ^ b for b in v)
                        nxt.append(w)
                        mask = sum(1 << (b - 1) for b in w[1:])
                        if mask not in spaces:
                            spaces[mask] = w
            bases = nxt
        spaces[full] = tuple(range(m + 1))
        self.spaces = [(mask, len(v).bit_length() - 1, v)
                       for mask, v in spaces.items()]
        self.spans = spans = np.ones(full + 1, dtype=bool)
        for mask, d, _ in self.spaces:
            if d == t - 1:
                for b in submasks(mask):
                    spans[b] = False

        perms = np.array(bases, dtype=np.uint16)
        permid = {v: i for i, v in enumerate(bases)}
        inv = np.array([permid[tuple(row)] for row in np.argsort(perms, axis=1)])
        images = np.left_shift(np.ones_like(perms[:, 1:]), perms[:, 1:] - 1)
        self.lo = lo = m // 2
        self.lomask = (1 << lo) - 1

        def lut(image):
            n, width = image.shape
            out = np.zeros((1 << width, n), dtype=np.uint16)
            for i in range(width):
                p = 1 << i
                out[p:2*p] = out[:p] | image[:, i]
            return out.T

        self.L = L = lut(images[:, :lo])
        self.R = R = lut(images[:, lo:])
        self.a0 = a0 = np.full(full + 1, -1, dtype=np.int32)
        self.g = g = np.zeros(full + 1, dtype=np.int32)
        self.tabs = {}
        for a in range(full + 1):
            if a0[a] >= 0:
                continue
            orbit = L[:, a & self.lomask] | R[:, a >> lo]
            vals, idx = np.unique(orbit, return_index=True)
            a0[vals] = a
            g[vals] = inv[idx]
            stab = np.flatnonzero(orbit == a)
            tab = np.full(full + 1, -2, dtype=np.int32)
            self.tabs[a] = tab
            for b in submasks(full ^ a):
                if tab[b] != -2:
                    continue
                vals_b = np.unique(L[stab, b & self.lomask] | R[stab, b >> lo])
                cid = -1
                if spans[a | b]:
                    cid = len(classes)
                    classes.append((t, a, b, len(vals) * len(vals_b)))
                tab[vals_b] = cid

    @cache
    def cid(self, a, b):
        p = self.g[a]
        b0 = int(self.L[p, b & self.lomask] | self.R[p, b >> self.lo])
        i = int(self.tabs[self.a0[a]][b0])
        assert i != -2
        return i

for t in range(5):
    geoms.append(Geometry(t))

targets = [i for i, (t, a, b, _) in enumerate(classes) if t == 4 and a and b]
full = geoms[4].full
noabs = [i for i in targets if classes[i][1] | classes[i][2] == full]
assert sum(classes[i][3] for i in noabs) == 2**15 - 2
assert sum(classes[i][3] for i in targets) == sum(
    (1 << m.bit_count()) - 2 for m in range(full + 1) if geoms[4].spans[m])
print("orbits no-absent/all, labelled all:", len(noabs), len(targets),
      sum(classes[i][3] for i in targets), flush=True)

@cache
def gaussian(k, p):
    if p == 0 or p == k:
        return 1
    return gaussian(k-1, p-1) + (1 << p) * gaussian(k-1, p)

weight = {(k,p,l): gaussian(k,p) * prod((1 << (k-p)) - (1 << j) for j in range(l))
          for k in range(K+1) for p in range(k+1) for l in range(5)}
F = [[0]*(K+1) for _ in classes]
H = {}

def project(mask, v):
    return sum(1 << (j-1) for j, b in enumerate(v[1:], 1) if mask & (1 << (b-1)))

# A lower flat of type (p,T,D) is itself a colored-fiber matroid:
# choose a section T -> P equal to (0,b) on D. Its thin mask is B intersect D.
# Thus every recurrence is at an upper flat with vertical kernel k and D=T.
for i in sorted(range(len(classes)), key=lambda i: (classes[i][0], classes[i][2].bit_count())):
    t, a, b, _ = classes[i]
    if t == 0:
        F[i][0] = 1
        continue
    groups = defaultdict(Counter)
    for _, d, v in geoms[t].spaces:
        aa, bb = project(a,v), project(b,v)
        gd = geoms[d]
        for D, e, _ in gd.spaces:
            j = gd.cid(aa, bb & D)
            if j >= 0:
                groups[d, d-e][j] += 1
    kmax = K if a else 0
    grouped = []
    for (d,l), cnt in groups.items():
        selfcount = cnt.pop(i, 0)
        lower = [(n,F[j]) for j,n in cnt.items()]
        sums = [sum(n * row[p] for n,row in lower) for p in range(kmax+1)]
        grouped.append((d,l,selfcount,sums))
    for k in range(kmax+1):
        rank = k+t
        totals = [0]*(rank+1)
        for d,l,selfcount,sums in grouped:
            for p in range(k-l+1):
                jump = rank-p-d
                if jump:
                    u = sums[p] + selfcount*F[i][p]
                    if u:
                        totals[jump] += weight[k,p,l] * u
        # A = sum_{proper lower} F_lower (-z)^jump; B is the same at
        # (-1)^jump, leaving F_lower evaluated at z in both sums.
        signed = [(-v if j & 1 else v) for j,v in enumerate(totals)]
        A = sum(v << (bits*j) for j,v in enumerate(signed))
        B = sum(signed)
        f, rem = divmod(B - (A << bits), z-1)
        assert not rem and f > 0
        F[i][k] = f
        if t == 4 and a and b and k >= 4:
            packed = f + A
            coeff = tuple((packed >> (bits*j)) & digit for j in range(rank))
            assert packed >> (bits*rank) == 0 and coeff == coeff[::-1] and coeff[0] > 0
            H[i,k] = coeff

print("incidence solves finished, seconds:", round(monotonic()-start, 2), flush=True)

def gamma(coeff):
    n = len(coeff)-1
    g = []
    for i in range(n//2+1):
        g.append(coeff[i] - sum(v*comb(n-2*j,i-j) for j,v in enumerate(g)))
    return tuple(g)  # descending coefficients of Q

def primitive(v):
    c = gcd(*v)
    return [a//c for a in v] if c != 1 else v

def signed_remainder(a,b):
    # Positive scaling at every pseudo-division step preserves Sturm signs.
    while len(a) >= len(b):
        g = gcd(a[0],b[0])
        m, n = abs(b[0])//g, a[0]//g * (1 if b[0]>0 else -1)
        h = [m*x for x in a]
        for j,v in enumerate(b):
            h[j] -= n*v
        p = next((p for p,v in enumerate(h) if v), len(h))
        a = h[p:]
    return primitive([-v for v in a]) if a else []

def changes(v):
    v = [x>0 for x in v if x]
    return sum(a != b for a,b in zip(v,v[1:]))

@cache
def sturm(q):
    a = primitive(list(q))
    b = primitive([v*(len(a)-1-j) for j,v in enumerate(a[:-1])])
    infsign, zero = [], []
    while a:
        infsign.append(a[0] * (-1)**(len(a)-1))
        zero.append(a[-1])
        a,b = b,signed_remainder(a,b) if b else []
    return changes(infsign),changes(zero)

def inspect(ids,k):
    hist = Counter()
    qs = []
    for i in ids:
        q = gamma(H[i,k])
        qs.append(q)
        vi, v0 = sturm(q)
        hist[(vi,v0)] += 1
        if q[-1] == 0 or vi-v0 != len(q)-1:
            x = sp.Symbol("x")
            h = sp.Poly.from_list(list(reversed(H[i,k])),x)
            sf = h.sqf_part()
            cnt = sf.count_roots(-sp.oo,0)
            if cnt != sf.degree():
                _,a,b,_ = classes[i]
                print("CANDIDATE s, thick, thin, ascending H, square-free degree, nonpositive roots:",
                      k,hex(a),hex(b),H[i,k],sf.degree(),cnt, flush=True)
                return False
    print("s", k, "orbits", len(ids), "distinct H", len(set(qs)),
          "Q Sturm (V(-inf),V(0)):", dict(hist), flush=True)
    return True

print("NO ABSENT")
passed = all(inspect(noabs,k) for k in (5,7))
if passed:
    print("ABSENCES ALLOWED")
    passed = all(inspect(targets,k) for k in range(4,13))
if passed:
    a = sum(1 << (j-1) for j in (1,2,4,8))
    for b in (full ^ a, sum(1 << (j-1) for j in (3,5,6,9,10))):
        i = geoms[4].cid(a,b)
        print("example s=5, thick, thin, ascending H, descending Q:",
              hex(a),hex(b),H[i,5],gamma(H[i,5]))
print("seconds:", round(monotonic()-start,2))
```

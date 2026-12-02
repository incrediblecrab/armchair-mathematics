```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, gcd
import numpy as np

def gaussian(n, k):
    if not 0 <= k <= n:
        return 0
    a = b = 1
    for i in range(k):
        a *= (1 << (n-i)) - 1
        b *= (1 << (k-i)) - 1
    return a // b

def points(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def span(m):
    s = {0}
    for v in points(m):
        if v not in s:
            s |= {u ^ v for u in s}
    return s

# Classify A by marking a hyperplane with the largest number of A-points.
# Within a marked hyperplane the group is GL(4,2); on its complement
# it acts by the same linear map followed by an arbitrary translation.
def linear_maps(images):
    if len(images) == 16:
        yield images
    else:
        for v in range(1, 16):
            if v not in images:
                yield from linear_maps(images + [v ^ x for x in images])

perms = np.array(list(linear_maps([0])), dtype=np.uint8)
ng = len(perms)
assert ng == 20160
pidx = {row.tobytes(): i for i, row in enumerate(perms)}
inverse = np.array([pidx[row.tobytes()] for row in
                    np.argsort(perms, axis=1).astype(np.uint8)])

def mask_tables(p):
    bits = np.left_shift(np.uint16(1), p.astype(np.uint16))
    def half(start):
        t = np.zeros((256, len(p)), dtype=np.uint16)
        for i in range(8):
            n = 1 << i
            t[n:2*n] = t[:n] | bits[:, start+i]
        return t
    return half(0), half(8)

lo, hi = mask_tables(perms)
def images(m):
    return lo[m & 255] | hi[m >> 8]

trlo, trhi = mask_tables(np.array([[v ^ a for v in range(16)]
                                   for a in range(16)]))
mm = np.arange(65536)
tr = trlo[mm & 255] | trhi[mm >> 8]
trmin = tr.min(axis=1)
trstab = (tr == mm[:, None]).sum(axis=1)
treps = np.where(trmin == mm)[0].tolist()
del tr

inside = np.full(65536, -1, dtype=int)
transport = np.full(65536, -1, dtype=int)
stab = {}
for r in range(0, 65536, 2):
    if inside[r] >= 0:
        continue
    im = images(r)
    inside[im] = r
    transport[im] = inverse
    if len(span(r)) == 16:
        stab[r] = np.where(im == r)[0]

charts = []
for h in range(1, 32):
    p = 1 << (h.bit_length()-1)
    vs = []
    for j in range(16):
        v = (j & (p-1)) | ((j & ~(p-1)) << 1)
        vs.append(v | (p if (h & v).bit_count() % 2 else 0))
    charts.append((sum(1 << v for v in vs),
                   [(1 << v, 1 << (v ^ p), 1 << i)
                    for i, v in enumerate(vs)], h))

areps = []
mass5 = 0
gl5 = (31*30*28*24*16)
for r, st in stab.items():
    normal = np.full(65536, -1, dtype=int)
    outside = []
    for m in treps:
        if normal[m] >= 0:
            continue
        im = lo[m & 255, st] | hi[m >> 8, st]
        oi = trmin[im]
        normal[oi] = m
        if m:
            outside.append((m, int((oi == m).sum()) * int(trstab[m])))
    normal = normal[trmin]
    n = r.bit_count()
    for m, marked_stab in outside:
        a = r | (m << 16)
        if any((a & mask).bit_count() > n for mask, _, _ in charts):
            continue
        equivalent = 1
        for mask, chart, h in charts:
            if h == 16 or (a & mask).bit_count() != n:
                continue
            u = sum(bit for vin, _, bit in chart if a & vin)
            c = int(inside[u])
            if c < r:
                break
            if c == r:
                v = sum(bit for _, vout, bit in chart if a & vout)
                i = transport[u]
                v = int(normal[lo[v & 255, i] | hi[v >> 8, i]])
                if v < m:
                    break
                equivalent += (v == m)
        else:
            den = equivalent * marked_stab
            assert gl5 % den == 0
            mass5 += gl5 // den
            areps.append(a)

spanning = [1]
for d in range(1, 6):
    spanning.append((1 << ((1 << d)-1)) -
                    sum(gaussian(d, k)*spanning[k] for k in range(d)))
breps = list(stab)
mass4 = sum(ng // len(stab[b]) for b in breps)
assert (mass4, mass5) == (spanning[4], spanning[5])
print("GL orbit counts (A,B), labelled masses:", (len(areps), len(breps)),
      (mass5, mass4), flush=True)

class Geometry:
    def __init__(self, d):
        levels = [[1]]
        for k in range(d):
            nxt = set()
            for s in levels[-1]:
                us = list(points(s))
                for v in range(1, 1 << d):
                    if not s & (1 << v):
                        nxt.add(s | sum(1 << (v ^ u) for u in us))
            levels.append(sorted(nxt))
        self.level = [np.array(row, dtype=np.int64) for row in levels]
        self.inc = {}
        self.cosets = [None]
        for j, v in enumerate(self.level):
            for i, u in enumerate(self.level[:j+1]):
                self.inc[i,j] = ((u[:,None] & v[None,:]) == u[:,None]).astype(np.int64)
            if j:
                self.cosets.append(np.array([[z ^ w for w in self.level[j-1]
                                              if w & z == w] for z in v]))
    def active(self, mask):
        return [np.array([True])] + [np.all((mask & c) != 0, axis=1)
                                     for c in self.cosets[1:]]

W, X = Geometry(5), Geometry(4)

# Only coefficients 0,...,4 are needed: the final polynomial has symmetry
# degree 8. This operation adds c(1+x+...+x^j) src modulo x^5.
def add_geom(dst, src, j, c):
    z = c * src
    for k in range(min(4, j)+1):
        dst[:,k:] += z[:,:5-k]

# P_s = sum over actual rank-s kernel flats F of K_A^{-1}(0,F).
def kernel_prefix(a):
    flat = W.active(a)
    f = [np.array([[1,0,0,0,0]], dtype=np.int64)]
    for s in range(1,6):
        p = np.zeros((len(W.level[s]),5), dtype=np.int64)
        for i in range(s):
            j = s-i
            add_geom(p, W.inc[i,s].T @ f[i], j, -((-1)**j))
        f.append(p * flat[s][:,None])
    return tuple(int(c) for p in f for c in p.sum(axis=0))

# KH*=T. For y>0 solve from the top; for y=0 leave out kernel-to-kernel
# terms, which are inverted separately by kernel_prefix.
def mixed_rhs(b):
    flat = X.active(b)
    h = {}
    for y in range(4,-1,-1):
        for s in range(5,-1,-1):
            n = len(X.level[y])
            d = 9-y-s
            p = np.zeros((n,5), dtype=object)
            if d <= 4:
                p[:,d] = (-1)**d
            for v in range(max(y,1),5):
                for u in range(s,6):
                    j = u-s+v-y
                    if not j:
                        continue
                    mult = gaussian(5-s,u-s) << ((5-u)*(v-y))
                    src = h[u,v] if v == y else X.inc[y,v] @ h[u,v]
                    add_geom(p, src, j, -((-1)**j)*mult)
            h[s,y] = p * flat[y][:,None]
    return [[int(c) for c in h[s,0][0]] for s in range(6)]

def gamma_map(b):
    rhs = mixed_rhs(b)
    h = np.array([[rhs[s][i-j] if i >= j else 0 for i in range(5)]
                  for s in range(6) for j in range(5)], dtype=object)
    g = h.copy()
    for i in range(5):
        for j in range(i):
            g[:,i] -= comb(8-2*j, i-j)*g[:,j]
    return g

def proper_nonuniform(m, d):
    if m == (1 << (1 << d))-2 or m.bit_count() == d:
        return False
    if m.bit_count() == d+1:
        v = 0
        for u in points(m):
            v ^= u
        return v != 0
    return True

areps.sort(key=lambda a: not proper_nonuniform(a,5))
breps.sort(key=lambda b: not proper_nonuniform(b,4))
prefix = np.array([kernel_prefix(a) for a in areps], dtype=object)
quartics = {}
for b in breps:
    for a, g in zip(areps, prefix @ gamma_map(b)):
        quartics.setdefault(tuple(g), (a,b))
allpts = lambda d: (1 << (1 << d))-2
gpg = tuple(np.array(kernel_prefix(allpts(5)),dtype=object) @ gamma_map(allpts(4)))
assert gpg[0] == 2**36
exA, exB = [1,2,3,4,8,16], [1,2,3,4,8]
maskof = lambda a: sum(1 << u for u in a)
ex = tuple(np.array(kernel_prefix(maskof(exA)),dtype=object) @ gamma_map(maskof(exB)))
assert ex in quartics
print("pairs, both proper nonuniform, distinct quartics:",
      len(areps)*len(breps),
      sum(proper_nonuniform(a,5) for a in areps)*sum(proper_nonuniform(b,4) for b in breps),
      len(quartics))
print("example A,B,G ascending:", exA, exB, ex)
print("PG(8,2) G ascending:", gpg, flush=True)

def eval4(g, t):
    a,b,c,d,e = g
    n,m = t.numerator,t.denominator
    return (((e*n+d*m)*n+c*m*m)*n+b*m**3)*n+a*m**4

gs = list(quartics)
lead, const = min(g[4] for g in gs), min(g[0] for g in gs)
assert lead > 0 and const > 0
grid = {Fraction(-n,1 << j) for j in range(12) for n in range(1,33)}
cuts = [Fraction(-2),Fraction(-1,2),Fraction(-15,128)]
grid = cuts + sorted(grid-set(cuts), key=lambda t: (abs(t.numerator)+t.denominator,t))
signs = {}
sample = gs[::max(1,len(gs)//64)]
for t in grid:
    ref = eval4(sample[0],t)
    sg = 1 if ref > 0 else -1
    if not ref or any(sg*eval4(g,t) <= 0 for g in sample):
        continue
    margin = min(sg*eval4(g,t) for g in gs)
    if margin <= 0:
        continue
    signs[t] = sg,margin
    cert = next(((a,b,c) for a,b,c in combinations(sorted(signs),3)
                 if [signs[v][0] for v in (a,b,c)] == [-1,1,-1]), None)
    if cert:
        print("COMMON CERTIFICATE: cuts", [str(t) for t in cert],
              "minimum signed cleared margins (lc, cuts, constant)",
              (lead, *(signs[t][1] for t in cert), const))
        break
else:
    def primitive(p):
        while p and not p[-1]:
            p.pop()
        if p:
            k = gcd(*p)
            p = [v//k for v in p]
        return p
    def sturm(g):
        p = primitive(list(g))
        q = primitive([i*p[i] for i in range(1,len(p))])
        seq = [p,q]
        while q:
            r = p[:]
            while len(r) >= len(q):
                shift = len(r)-len(q)
                c = r[-1]*(1 if q[-1]>0 else -1)
                r = [abs(q[-1])*v for v in r]
                for i,z in enumerate(q):
                    r[i+shift] -= c*z
                r = primitive(r)
            if not r:
                break
            p,q = q,[-v for v in r]
            seq.append(q)
        def var(values):
            s = [v>0 for v in values if v]
            return sum(a!=b for a,b in zip(s,s[1:]))
        return (5-len(seq[-1]),
                var([p[-1]*(-1)**(len(p)-1) for p in seq]),
                var([p[0] for p in seq]),
                var([p[-1] for p in seq]))
    hist = Counter()
    for g,(a,b) in quartics.items():
        sq,vneg,vzero,vpos = key = sturm(g)
        hist[key] += 1
        if vneg-vzero < sq:
            print("RECHECK CANDIDATE A,B,G and Sturm:", list(points(a)),list(points(b)),g,key)
            break
    print("Sturm histogram (squarefree degree, V(-inf),V(0),V(+inf)):", dict(hist))
```

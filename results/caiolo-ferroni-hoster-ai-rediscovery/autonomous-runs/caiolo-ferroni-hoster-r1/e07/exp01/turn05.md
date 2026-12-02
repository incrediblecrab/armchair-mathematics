```python
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, product
from math import comb, log
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
bits = (1, 2, 4, 8)
ids = [tuple(i for i in range(4) if m & (1 << i)) for m in range(16)]
subs = [tuple(sum(1 << i for j, i in enumerate(I) if m & (1 << j))
              for m in range(1 << len(I))) for I in ids]
V = tuple(0 if not m else 2 if len(ids[m]) == 1 else
          3 if len(ids[m]) == 2 and m != 12 else 4 for m in range(16))
covers = (1, 2, 4, 8, 5, 9, 6, 10, 7, 11, 15)
gens = (V, tuple(min(3, len(I)) for I in ids),
        tuple(min(2, len(ids[13 & m])) for m in range(16)),
        tuple(min(2, len(ids[14 & m])) for m in range(16))) + tuple(
        tuple(int(bool(s & m)) for m in range(16)) for s in covers)
wt = tuple(g[15] for g in gens)
perms = []
for a, b in product(range(2), repeat=2):
    p = (1 << a, 1 << (1-a), 1 << (2+b), 1 << (3-b))
    perms.append((0, 1, 2+a, 3-a) + tuple(
        4+covers.index(sum(p[i] for i in ids[s])) for s in covers))

def build(z):
    terms = [(v, g) for v, g in zip(z, gens) if v]
    return tuple(V[m]+sum(v*g[m] for v, g in terms) for m in range(16))

def overlap(f):
    for k in bits:
        rest = [i for i in bits if i != k]
        if all(f[k|i] > f[k] for i in rest) and sum(
            f[k|i|j] < f[15] and f[k|i|j]+f[k] < f[k|i]+f[k|j]
            for i, j in combinations(rest, 2)) >= 2:
            return True
    return False

def coeffs(J, L):
    if not J:
        if L == 0:
            yield ()
        return
    if len(J) == 1:
        if L > 0 and L % wt[J[0]] == 0:
            yield (L//wt[J[0]],)
        return
    for v in range(1, L//wt[J[0]]+1):
        for tail in coeffs(J[1:], L-v*wt[J[0]]):
            yield (v,)+tail

def cases(r, directions, require_overlap):
    for a in range((r-4)//4+1):
        L = r-4-4*a
        for k in directions:
            for J in combinations(range(1, 15), k):
                for C in coeffs(J, L):
                    z = [a]+[0]*14
                    for i, v in zip(J, C):
                        z[i] = v
                    z = tuple(z)
                    orb = {tuple(z[j] for j in p) for p in perms}
                    if z != min(orb):
                        continue
                    f = build(z)
                    if not require_overlap or overlap(f):
                        yield f, len(orb)

def restrict(p, K, D):
    return tuple(p[K|m]-p[K] for m in subs[D])

@lru_cache(maxsize=256)
def coords(shape):
    a = np.indices(shape, dtype=np.int16).reshape(len(shape), -1)
    return a, tuple((s, a[list(ids[s])].sum(axis=0))
                    for s in range(1 << len(shape)) if len(ids[s]) >= 2)

@lru_cache(maxsize=2048)
def admissible(p):
    M = len(p)-1
    shape = tuple(p[1 << i] for i in ids[M])
    if not min(shape):
        return None
    a, sums = coords(shape)
    ok = np.ones(a.shape[1], dtype=bool)
    for s, w in sums:
        ok &= w < p[s]
    t = a[:, ok]
    deg = t.sum(axis=0)
    return (tuple(t), deg, int(deg.max())) if deg.size else None

@lru_cache(None)
def translation(c):
    return np.array([[comb(c, j-i) if i <= j else 0 for j in range(c)]
                     for i in range(c)], dtype=object)

def engine(r):
    d = (r-1)//2
    sh = 4+4*r+r*(8*r).bit_length()
    B = 1 << sh
    u = [1, 1]
    for _ in range(2, r+1):
        u.append(u[-1]-B*u[-2])
    signed = [(-1)**(i+1)*v for i, v in enumerate(u)]
    end = [0]+[(-1)**(i+1)*u[i-1] for i in range(1, r+1)]

    @lru_cache(maxsize=768)
    def lower(p, j):
        return raw(p, j, False)

    @lru_cache(maxsize=768)
    def slab(p, h, j, top, mx):
        vals = []
        sc = end if top else signed
        for k in range(mx+1):
            a = np.zeros(lower(p, k).shape, dtype=object)
            for v in range(j+1):
                delta = h-p[-1]-k-v
                assert delta > 0
                a += sc[delta]*comb(j, v)*lower(p, k+v)
            vals.append(a)
        return np.stack(vals, axis=-1)

    def raw(p, j, top):
        M = len(p)-1
        h = p[-1]+j
        shape = tuple(p[1 << i] for i in ids[M])
        if not h:
            return np.ones(shape, dtype=object)
        out = np.zeros(shape, dtype=object)
        for v in range(j):
            out += comb(j, v)*signed[j-v]*lower(p, v)
        for K in range(M):
            D = M ^ K
            geom = admissible(restrict(p, K, D))
            if geom is None:
                continue
            t, deg, mx = geom
            view = out.transpose(ids[K]+ids[D])
            view[(slice(None),)*len(ids[K])+t] += slab(
                restrict(p, 0, K), h, j, top, mx)[..., deg]
        return out

    def unpack(v):
        assert isinstance(v, (int, np.integer))
        v = int(v)
        g = []
        for _ in range(d+1):
            z = ((v+(B >> 1)) & (B-1))-(B >> 1)
            g.append(z)
            v = (v-z) >> sh
        assert v == 0
        return tuple(g)

    def tensor(f):
        out = raw(f, 0, True)
        for i, b in enumerate(bits):
            out = np.moveaxis(np.tensordot(translation(f[b]), out, axes=(1, i)), 0, i)
        return out

    def clear():
        lower.cache_clear()
        slab.cache_clear()
    return tensor, unpack, clear

def sturm(g, r):
    h = [sum(z*comb(r-1-2*j, k-j) for j, z in enumerate(g)
             if 0 <= k-j <= r-1-2*j) for k in range(r)]
    x = sp.Symbol('x')
    H = sp.Poly.from_list(h[::-1], x, domain=sp.QQ)
    cert = []
    for p, m in H.sqf_list()[1]:
        assert p.eval(0)
        chain = p.sturm()
        def var(s):
            s = [(v > 0) for v in s if v]
            return sum(int(bool(a != b)) for a, b in zip(s, s[1:]))
        L = var([(-1)**q.degree()*q.LC() for q in chain])
        R = var([q.eval(0) for q in chain])
        cert.append((p.degree(), m, L, R))
    return h, cert, sum(m*(L-R) for _, m, L, R in cert)

old = {
    14: ('1/256','1/32','1/8','1/2','1'),
    15: ('1/512','1/64','1/16','1/4','1','2'),
    16: ('1/512','1/64','1/16','1/8','1/2','1'),
    17: ('1/1024','1/128','1/32','1/8','1/4','1','2'),
    18: ('1/1024','1/128','1/32','1/16','1/4','1/2','1')
}

def select_points(r, tensor, unpack, inputs):
    # Approximation is used ONLY to choose rational points for the exact pass.
    grid = sorted({Fraction(m, 32)*Fraction(2)**e
                   for m in range(32, 64) for e in range(-16, 5)})
    x = -np.array(grid, dtype=float)
    pos = np.ones(len(x), bool)
    neg = pos.copy()
    seen = set()
    ref = None
    for f, _ in inputs:
        A = tensor(f)
        if ref is None:
            ref = sorted(-v.real for v in np.roots(unpack(A.flat[0])[::-1])
                         if abs(v.imag) < 1e-9 and v.real < 0)
        vals = set(A.flat)
        vals.discard(0)
        work = list(vals-seen)
        if len(seen) > 40000:
            seen.clear()
        seen.update(vals)
        ix = np.flatnonzero(pos|neg)
        for j in range(0, len(work), 192):
            g = np.array([unpack(v) for v in work[j:j+192]], dtype=float)
            y = g[:, -1, None] + np.zeros(len(ix))
            for col in g[:, -2::-1].T:
                y = y*x[ix] + col[:, None]
            pos[ix] &= (y.min(axis=0) >= 0)
            neg[ix] &= (y.max(axis=0) <= 0)
    assert len(ref) == (r-1)//2
    chosen, bands = [], []
    for j, (lo, hi) in enumerate(zip(ref, ref[1:]), 1):
        ok = neg if j % 2 else pos
        pts = [q for q, good in zip(grid, ok) if good and lo < q < hi]
        if not pts:
            return None, (j, lo, hi)
        l, h = log(float(pts[0])), log(float(pts[-1]))
        mid = [q for q in pts if l+0.20*(h-l) <= log(float(q)) <= h-0.20*(h-l)]
        chosen.append(min(mid or pts, key=lambda q:(q.denominator, abs(log(float(q))-(l+h)/2))))
        bands.append((str(pts[0]), str(pts[-1])))
    return tuple(chosen), bands

def verifier(r, unpack, points):
    d = (r-1)//2
    tests = [(1,)+(0,)*d]
    for j, q in enumerate(points, 1):
        tests.append(tuple((-1)**j*(-q.numerator)**i*q.denominator**(d-i)
                           for i in range(d+1)))
    tests.append((0,)*d+(1,))
    @lru_cache(maxsize=49152)
    def sign(v):
        g = unpack(v)
        z = min(sum(a*b for a, b in zip(g, s)) for s in tests)
        return (z > 0)-(z < 0)
    def check(A):
        if sign(A.flat[0]) != 1:
            return (0,)*4
        for v in set(A.flat):
            if v and sign(v) < 0:
                return tuple(map(int, np.argwhere(A == v)[0]))
        return None
    return check

def certify(r, label, rows, tensor, unpack, check):
    good = labels = misses = 0
    for f, w in rows:
        if monotonic()-start > 247:
            print("PARTIAL", r, label, "passed classes/labelled", good, labels,
                  "misses", misses, flush=True)
            return False
        A = tensor(f)
        ix = check(A)
        if ix is None:
            good += 1
            labels += w
        else:
            misses += 1
            if misses == 1:
                print("FIRST NEWTON MISS", r, label, f, ix, unpack(A[ix]), flush=True)
            # A coefficient is not itself a matroid. Test actual size vectors.
            caps = tuple(f[b] for b in bits)
            for delta in [(0,)*4, ix, tuple(1024 if k else 0 for k in ix)]:
                weights = [[comb(n, j) if j <= n else 0 for j in range(c)]
                           for n, c in zip(delta, caps)]
                g = [0]*((r-1)//2+1)
                for e in np.ndindex(A.shape):
                    wgt = 1
                    for i in range(4):
                        wgt *= weights[i][e[i]]
                    if wgt and A[e]:
                        for j, v in enumerate(unpack(A[e])):
                            g[j] += wgt*v
                h, cert, count = sturm(g, r)
                if count < r-1:
                    print("COUNTEREXAMPLE mask order", f, "n", tuple(
                        c+n for c,n in zip(caps,delta)), "G",g,"H",h,
                        "square-free Sturm (deg,m,V(-inf),V(0))", cert, flush=True)
                    raise SystemExit
    print("COMPLETE", r, label, "passed classes/labelled", good, labels,
          "misses", misses, "elapsed", round(monotonic()-start,1), flush=True)
    return True

for r in (18, 14, 17, 16, 15):
    tensor, unpack, clear = engine(r)
    small = list(cases(r, range(3), False))
    three = list(cases(r, [3], True))
    if r in (18, 14):
        # Include every two-direction face and a deterministic subsample of
        # three-direction profiles with surviving overlap during calibration.
        points, bands = select_points(r, tensor, unpack, small+three[::max(1,len(three)//60)])
        print("rank",r,"interior common grid bands",bands,"new separator magnitudes",
              None if points is None else list(map(str,points)),flush=True)
        if points is None:
            clear()
            continue
        f = (0, 3, r-4, r-2, 3, 5, r-2, r, 3, 5, r-2, r, 6, 7, r, r)
        g = unpack(tensor(f).flat[0])
        h, cert, count = sturm(g,r)
        print("previous origin miss",r,"f",f,"n",tuple(f[b] for b in bits),
              "G",g,"H",h,"Sturm",cert,"negative roots",count,flush=True)
        if count < r-1:
            raise SystemExit
        check = verifier(r, unpack, points)
        if not certify(r,"all <=2 directions",small,tensor,unpack,check):
            break
    else:
        points = tuple(map(Fraction, old[r]))
        check = verifier(r, unpack, points)
    if not certify(r,"exactly 3 directions with overlap",three,tensor,unpack,check):
        break
    clear()
```

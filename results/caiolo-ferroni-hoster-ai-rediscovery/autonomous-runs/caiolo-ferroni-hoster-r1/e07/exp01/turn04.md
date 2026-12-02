```python
from functools import lru_cache
from fractions import Fraction
from itertools import product, combinations
from math import comb
from time import monotonic
import numpy as np

start = monotonic()
bits = (1, 2, 4, 8)
ids = [tuple(i for i in range(4) if (1 << i) & s) for s in range(16)]
subs = [tuple(sum(1 << i for j, i in enumerate(I) if (1 << j) & m)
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

def orbit(z):
    return {tuple(z[j] for j in p) for p in perms}

def profile(z):
    terms = [(v, g) for v, g in zip(z, gens) if v]
    return tuple(V[m]+sum(v*g[m] for v, g in terms) for m in range(16))

def inverse(f):
    w = [0]*16
    for s in range(1, 16):
        w[s] = f[15]-f[15 ^ s]-sum(w[k] for k in subs[s][:-1])
    p, A, B = w[3], -w[13], -w[14]
    g = A+B-p-w[12]
    return (g-1, p, A-p-g, B-p-g, w[1], w[2], w[4], w[8],
            w[5]-A, w[9]-A, w[6]-B, w[10]-B, w[7]+p, w[11]+p, w[15]-p-g)

def weighted(L, i=0):
    if i == len(wt)-1:
        yield (L,)
    else:
        for j in range(L//wt[i]+1):
            for tail in weighted(L-j*wt[i], i+1):
                yield (j,)+tail

def faces(r):
    # Every profile on a face containing V with at most two other
    # generator directions. Allow arbitrarily unequal multiplicities.
    for a in range((r-4)//4+1):
        L = r-4-4*a
        z = [a]+[0]*14
        if not L:
            yield tuple(z)
            continue
        for i in range(1, 15):
            if not L % wt[i]:
                z[i] = L//wt[i]
                yield tuple(z)
                z[i] = 0
            for j in range(i+1, 15):
                for v in range(1, L//wt[i]+1):
                    R = L-v*wt[i]
                    if R > 0 and not R % wt[j]:
                        z[i], z[j] = v, R//wt[j]
                        yield tuple(z)
                        z[i] = z[j] = 0

def overlap(f):
    for k in bits:
        rest = [i for i in bits if i != k]
        if all(f[k|i] > f[k] for i in rest) and sum(
            f[k|i|j] < f[15] and f[k|i|j]+f[k] < f[k|i]+f[k|j]
            for i, j in combinations(rest, 2)) >= 2:
            return True
    return False

sep = {
    9: ('1/32','1/4','1'),
    13: ('1/128','1/32','1/8','1/2','1'),
    14: ('1/256','1/32','1/8','1/2','1'),
    15: ('1/512','1/64','1/16','1/4','1','2'),
    16: ('1/512','1/64','1/16','1/8','1/2','1'),
    17: ('1/1024','1/128','1/32','1/8','1/4','1','2'),
    18: ('1/1024','1/128','1/32','1/16','1/4','1/2','1')
}

def restrict(p, K, D):
    return tuple(p[K|m]-p[K] for m in subs[D])

@lru_cache(maxsize=256)
def coords(shape):
    a = np.indices(shape, dtype=np.int16).reshape(len(shape), -1)
    return a, tuple((s, a[list(ids[s])].sum(axis=0))
                    for s in range(1 << len(shape)) if len(ids[s]) >= 2)

@lru_cache(maxsize=1536)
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
    tests = [(1,)+(0,)*d]
    for j, q in enumerate(map(Fraction, sep[r]), 1):
        tests.append(tuple((-1)**j*(-q.numerator)**i*q.denominator**(d-i)
                           for i in range(d+1)))
    tests.append((0,)*d+(1,))

    @lru_cache(maxsize=2048 if r <= 13 else 512)
    def lower(p, j):
        return raw(p, j, False)

    @lru_cache(maxsize=2048 if r <= 13 else 512)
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
            v = out.transpose(ids[K]+ids[D])
            v[(slice(None),)*len(ids[K])+t] += slab(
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

    @lru_cache(maxsize=32768)
    def flags(v):
        g = unpack(v)
        z = min(sum(a*b for a, b in zip(g, s)) for s in tests)
        return (z > 0)-(z < 0)

    def check(f):
        out = raw(f, 0, True)
        for i, b in enumerate(bits):
            out = np.moveaxis(np.tensordot(translation(f[b]), out, axes=(1, i)), 0, i)
        if flags(out.flat[0]) != 1:
            return ((0,)*4, unpack(out.flat[0]))
        for v in set(out.flat):
            if v and flags(v) < 0:
                ix = tuple(map(int, np.argwhere(out == v)[0]))
                return ix, unpack(v)
        return None

    def clear():
        lower.cache_clear()
        slab.cache_clear()
        flags.cache_clear()
    return check, clear

def sweep(r, kind, stream, skip=0):
    check, clear = engine(r)
    classes = labelled = skipped_labels = missed = overlapping = 0
    tick = monotonic()
    for z in stream:
        orb = orbit(z)
        if min(orb) != z:
            continue
        if classes < skip:
            classes += 1
            labelled += len(orb)
            skipped_labels = labelled
            if classes == skip:
                assert (classes, labelled) == (16856, 65116)
            continue
        if monotonic()-start > 247:
            print('PARTIAL', kind, r, 'classes', classes, 'labelled', labelled,
                  'previously checked', skip, 'new misses', missed, flush=True)
            clear()
            return False
        f = profile(z)
        assert f[15] == r and inverse(f) == z
        fail = check(f)
        classes += 1
        labelled += len(orb)
        overlapping += int(overlap(f))
        if fail is not None:
            missed += 1
            if missed == 1:
                print('FIRST NEWTON SEPARATOR MISS', r, 'f', f, 'term', fail, flush=True)
    print('COMPLETE', kind, r, 'classes', classes, 'labelled', labelled,
          'previously checked', (skip, skipped_labels), 'new overlap classes', overlapping,
          'new misses', missed, 'seconds', round(monotonic()-tick, 2), flush=True)
    clear()
    return True

# Finish the deterministic lexicographic rank-13 enumeration from turn 3.
if sweep(13, 'whole cone', weighted(9), skip=16856):
    for r in (18, 17, 16, 15, 14):
        if not sweep(r, 'at most two directions besides V', faces(r)):
            break
```

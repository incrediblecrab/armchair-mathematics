```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import factorial, gcd, lcm
from time import monotonic
import numpy as np

def audit(name, gens, N):
    start = monotonic()
    n = len(gens[0])
    identity = bytes(range(n))
    trans = [bytes.maketrans(identity, g) for g in gens]
    els = [identity]
    index = {identity: 0}
    for a in els:
        for t in trans:
            b = a.translate(t)
            if b not in index:
                assert len(els) < N, (name, "order exceeds expected value")
                index[b] = len(els)
                els.append(b)
    assert len(els) == N < 65535
    P = np.frombuffer(b"".join(els), np.uint8).reshape(N, n)
    dt = np.uint16
    allg = np.arange(N, dtype=dt)
    inv = np.array([index[bytes(np.argsort(row).astype(np.uint8))] for row in P], dtype=dt)

    # Encode elements by images of a base. Use a stabilizer U and a
    # transversal to implement multiplication in O((|U|+[G:U])|G|) space.
    base, levels = [], [allg]
    while len(levels[-1]) > 1:
        current = P[levels[-1]]
        b = int(np.argmin(np.sum(current == np.arange(n), axis=0)))
        base.append(b)
        levels.append(levels[-1][current[:, b] == b])
    assert n**len(base) < 2**63
    images = P[:, base]
    f = n**np.arange(len(base), dtype=np.int64)
    keys = images @ f
    assert len(np.unique(keys)) == N
    if n**len(base) <= 4000000:
        dense = np.full(n**len(base), 65535, dtype=dt)
        dense[keys] = allg
        def lookup(img):
            return dense[img @ f]
    else:
        ordering = np.argsort(keys)
        sk = keys[ordering]
        def lookup(img):
            return ordering[np.searchsorted(sk, img @ f)].astype(dt)

    j = min(range(len(levels)), key=lambda j: len(levels[j])+N//len(levels[j]))
    U = levels[j]
    _, first, ti = np.unique(images[:, :j] @ f[:j], return_index=True, return_inverse=True)
    ti = ti.ravel()
    un = lookup(P[inv[first[ti], None], images])
    ui = np.searchsorted(U, un)
    assert np.array_equal(U[ui], un)
    def rights(elements):
        return np.stack([lookup(P[b, images]) for b in elements])
    RU, RT = rights(U), rights(first)
    def mul(a, b):
        return RT[ti[b], RU[ui[b], a]]
    assert np.all(mul(allg, inv) == 0)
    @lru_cache(maxsize=128)
    def right(x):
        return mul(allg, x)
    ambient_gens = [index[g] for g in gens]
    conjs = [mul(mul(s, allg), inv[s]) for s in ambient_gens]

    # Register actual subgroups under conjugacy, never merging classes
    # just because they have equal order or isomorphic representatives.
    reps, generators, lengths, owner, extended = [], [], [], {}, []
    def register(H, gs):
        key = H.tobytes()
        if key in owner:
            return owner[key]
        i = len(reps)
        owner[key] = i
        orbit = [H]
        for K in orbit:
            for conj in conjs:
                L = np.sort(conj[K])
                key = L.tobytes()
                if key not in owner:
                    owner[key] = i
                    orbit.append(L)
                else:
                    assert owner[key] == i
        reps.append(H)
        generators.append(gs)
        lengths.append(len(orbit))
        extended.append(False)
        return i

    register(np.array([0], dtype=dt), ())
    cls = np.empty(N, dtype=dt)
    order = np.empty(N, dtype=dt)
    for x in range(N):
        a, powers = x, [0]
        urow, trow = RU[ui[x]], RT[ti[x]]
        while a:
            powers.append(a)
            a = trow[urow[a]]
        C = np.array(sorted(powers), dtype=dt)
        cls[x] = register(C, (x,))
        order[x] = len(C)
    cyclic = range(len(reps))
    k = 2
    while (factorial(k)//2) % N:
        k += 1
    allowed = [h for h in range(1, N//k+1) if N % h == 0]
    @lru_cache(None)
    def cap(h, d):
        m = lcm(h, d)
        return max((a for a in allowed if a > h and a % m == 0), default=0)

    extended[0] = True
    for i, H in enumerate(reps):
        h, gs = len(H), generators[i]
        if h == 1 or not cap(h, 1):
            continue
        inside = np.zeros(N, dtype=bool)
        inside[H] = True
        normal = np.ones(N, dtype=bool)
        for s in gs:
            normal &= inside[mul(mul(allg, s), inv)]
        normal = allg[normal]
        assert len(normal)*lengths[i] == N
        cos = np.full(N, 65535, dtype=dt)
        cosreps = []
        for x in range(N):
            if cos[x] == 65535:
                cos[mul(H, x)] = x
                cosreps.append(x)
        assert len(cosreps)*h == N
        oldrows = [right(s) for s in gs]
        done = np.zeros(N, dtype=bool)
        for x in cosreps[1:]:
            if done[x]:
                continue
            y = mul(mul(normal, x), inv[normal])
            done[cos[y]] = done[cos[inv[y]]] = True
            limit = cap(h, int(order[x]))
            if not limit:
                continue
            # Every word evaluated here belongs to <H,x>; its order
            # divides the size of any proper subgroup containing <H,x>.
            sample = H if h <= 24 else H[::max(1, h//24)]
            d = lcm(int(order[x]), *map(int, np.unique(order[mul(sample, x)])))
            limit = cap(h, d)
            if not limit:
                continue
            seen = inside.copy()
            front = mul(H, x)
            seen[front] = True
            size = 2*h
            rows = oldrows + [right(x)]
            while size <= limit:
                fresh = []
                for row in rows:
                    v = row[front]
                    v = v[~seen[v]]
                    if len(v):
                        fresh.append(v)
                        seen[v] = True
                        size += len(v)
                if not fresh:
                    break
                front = np.concatenate(fresh)
            if size <= limit:
                assert N % size == 0
                register(allg[seen], gs+(x,))
                extended[i] = True

    weight = {}
    counts = Counter(map(int, cls))
    for c in cyclic:
        d = len(reps[c])
        diag, rem = divmod(N, d*lengths[c])
        assert rem == 0
        phi = sum(gcd(a, d) == 1 for a in range(1, d+1))
        weight[c], rem = divmod(N*phi, d*diag)
        assert rem == 0 and weight[c] == counts[c]
    assert sum(weight.values()) == N
    results = []
    for i, H in enumerate(reps):
        if extended[i]:
            continue
        h = len(H)
        assert lengths[i]*h == N
        local = Counter(map(int, cls[H]))
        marks = {}
        for c in cyclic:
            marks[c], rem = divmod((N//h)*local[c], weight[c])
            assert rem == 0
        assert sum(weight[c]*marks[c] for c in cyclic) == N
        omitted = tuple((c, len(reps[c]), weight[c]) for c in cyclic if marks[c] == 0)
        D = sum(w for _, _, w in omitted)
        results.append((N//h, D, Fraction(D, N)))
        if 325*D <= 89*N:
            print("NONPOSITIVE", name, "stabilizer generators (zero-based image lists)",
                  [list(els[s]) for s in generators[i]], "omitted", omitted, flush=True)
    best = min(r[2] for r in results)
    print(name, "subgroup classes including G", len(reps)+1, "cyclic classes", len(cyclic),
          "unrestricted mass", sum(weight.values()), "maximal classes", len(results),
          "\n  (degree,D,delta):", [(a,b,str(c)) for a,b,c in sorted(results)],
          "\n  minimum minus bound", best-Fraction(89,325),
          "seconds", round(monotonic()-start,1), flush=True)

def point_action(points, maps, normalize):
    loc = {v: i for i,v in enumerate(points)}
    gs = [bytes(loc[normalize(f(*v))] for v in points) for f in maps]
    assert all(len(set(g)) == len(points) for g in gs)
    return gs

# Hermitian form x^3*z + y^4 + z^3*x on F9^3, F9=F3[i], i^2=-1.
def add(x,y):
    return (x%3+y%3)%3 + 3*((x//3+y//3)%3)
def neg(x):
    return (-x)%3 + 3*((-(x//3))%3)
def m(x,y):
    a,b,c,d=x%3,x//3,y%3,y//3
    return (a*c-b*d)%3+3*((a*d+b*c)%3)
def bar(x):
    return x%3+3*((-(x//3))%3)
def norm9(v):
    a = next(x for x in v if x)
    u = next(x for x in range(1,9) if m(a,x)==1)
    return tuple(m(u,x) for x in v)
Upts = sorted({norm9((x,y,z)) for x,y,z in product(range(9),repeat=3)
               if (x or y or z) and add(add(m(bar(x),z),m(bar(y),y)),m(bar(z),x))==0})
assert len(Upts)==28
def tr9(a,b):
    return lambda x,y,z:(add(add(x,neg(m(bar(a),y))),m(b,z)),add(y,m(a,z)),z)
ugs = point_action(Upts, [tr9(1,1), tr9(3,1), tr9(0,3),
                         lambda x,y,z:(z,neg(y),x)], norm9)
audit("PSU3(3)", ugs, 6048)

def binary_field(q, poly):
    def times(a,b):
        r = 0
        while b:
            if b&1:
                r ^= a
            b >>= 1
            a <<= 1
            if a&q:
                a ^= poly
        return r
    def power(a,e):
        r = 1
        for _ in range(e % (q-1)):
            r = times(r,a)
        return r
    def norm(v):
        u = power(next(a for a in v if a),-1)
        return tuple(times(u,a) for a in v)
    return times,power,norm

m4,_,norm4 = binary_field(4,7)
Lpts = sorted({norm4(v) for v in product(range(4),repeat=3) if any(v)})
lgs = point_action(Lpts, [lambda x,y,z:(y,z,x), lambda x,y,z:(x^y,y,z),
                          lambda x,y,z:(x^m4(2,y),y,z)], norm4)
audit("PSL3(4)", lgs, 20160)

def cycle(n,*seq):
    p = list(range(n))
    for a,b in zip(seq,seq[1:]+seq[:1]):
        p[a]=b
    return bytes(p)
audit("A8", [cycle(8,*range(7)),cycle(8,0,1,7)], 20160)

def norm3(v):
    u = next(a for a in v if a)
    return tuple(a*u%3 for a in v)
Spts = sorted({norm3(v) for v in product(range(3),repeat=4) if any(v)})
def tr3(a):
    def act(*v):
        d = v[0]*a[2]+v[1]*a[3]-v[2]*a[0]-v[3]*a[1]
        return tuple((v[j]+d*a[j])%3 for j in range(4))
    return act
sgs = point_action(Spts, [tr3(a) for a in
    [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,1,0,0)]], norm3)
audit("PSp4(3) = PSU4(2)", sgs, 25920)

m8,p8,norm8 = binary_field(8,11)
def suz_point(a,b):
    return (1,a,m8(a,p8(a,4))^b,m8(m8(a,a),p8(a,4))^m8(a,b)^m8(m8(b,b),m8(b,b)))
# p8 reduces exponents modulo 7; only the positive exponent 4 occurs at zero.
Zpts = sorted([suz_point(a,b) for a,b in product(range(8),repeat=2)]+[(0,0,0,1)])
zgs = point_action(Zpts, [
    lambda x,y,z,w:(x,x^y,x^y^z,x^z^w),
    lambda x,y,z,w:(m8(p8(2,5),x),m8(2,y),m8(p8(2,-1),z),m8(p8(2,-5),w)),
    lambda x,y,z,w:(w,z,y,x)], norm8)
audit("Sz(8)", zgs, 29120)
```

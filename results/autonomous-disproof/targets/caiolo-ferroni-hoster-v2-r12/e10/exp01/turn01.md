```python
from collections import defaultdict, deque
from functools import cache
from math import comb
import numpy as np
import sympy as sp

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length() - 1
        m ^= t

@cache
def chart(s):
    # Binary chart coordinates start with 1_side and e_endpoint.
    n = 1 << s
    def translate(m, v):
        return sum(1 << (i ^ v) for i in bits(m))
    linear, todo = {1}, [1]
    while todo:
        m = todo.pop()
        for v in range(1, n):
            if not (m >> v) & 1:
                u = m | translate(m, v)
                if u not in linear:
                    linear.add(u)
                    todo.append(u)
    flats = {0} | {translate(m, v) for m in linear for v in range(n)}
    gens = [[1 << (i ^ (((i >> j) & 1) << k)) for i in range(n)]
            for j in range(2, s) for k in range(s) if j != k]
    lookup, orbits = {}, []
    for m in sorted(flats):
        if m in lookup:
            continue
        idx = len(orbits)
        lookup[m] = idx
        orbit = [m]
        for u in orbit:
            for g in gens:
                v = sum(g[i] for i in bits(u))
                if v not in lookup:
                    lookup[v] = idx
                    orbit.append(v)
        orbits.append(orbit)
    assert set(lookup) == flats
    return lookup, orbits

def twice(v, low):
    a, b = v & low, (v >> 1) & low
    return b | ((a ^ b) << 1)

def multiples(v, low):
    t = twice(v, low)
    return (0, v, t, v ^ t)

def normalize(v, low):
    if not v:
        return 0
    p = 2 * ((v.bit_length() - 1) // 2)
    return multiples(v, low)[(0, 1, 3, 2)[v >> p]]

def coefficient_sum(terms, rank, chow=False):
    out = [0] * (rank + (not chow))
    for k, count, poly in terms:
        gap = rank - k
        w = (1 if gap % 2 else -1) * int(count)
        for i, c in enumerate(poly):
            for j in range(gap + (not chow)):
                out[i+j] += w*c
    return out

y = sp.Symbol("y")
def certificate(H):
    n = len(H)-1
    z = H.copy()
    gamma = []
    for k in range(n//2+1):
        c = z[k]
        gamma.append(c)
        for j in range(n-2*k+1):
            z[k+j] -= c * comb(n-2*k,j)
    assert not any(z)
    Q = sp.Poly.from_list(gamma, gens=y)
    sf = Q.sqf_part()
    zero = int(sf.eval(0) == 0)
    if zero:
        sf = sf.exquo(sp.Poly(y,y))
    seq = sf.sturm()
    def variations(vals):
        s = [sp.sign(v) for v in vals if v != 0]
        return sum(a != b for a,b in zip(s,s[1:]))
    V = (variations([p.LC()*(-1)**p.degree() for p in seq]),
         variations([p.eval(0) for p in seq]),
         variations([p.LC() for p in seq]))
    return gamma, Q.degree(), sf.degree(), zero, V

def explicit(a, b, deleted):
    na, nb = 1 << a, 1 << b
    low = sum(1 << (2*i) for i in range(a+b))
    A, B = 1, 1 << (2*a)
    def binary(i):
        return sum(1 << (2*j) for j in bits(i))
    pa = [2*A ^ B ^ binary(i) for i in range(na)]
    pb = [A ^ 2*B ^ (binary(i) << (2*a)) for i in range(nb)]
    pe = [(u*A) ^ ((1^u)*4*A) ^ (v*B) ^ ((1^v)*4*B)
          for u,v in [(2,3),(3,2)]] if deleted else []
    points = pa+pb+pe
    assert len({normalize(v,low) for v in points}) == na+nb-2+2*deleted
    la, oa = chart(a)
    lb, ob = chart(b)
    def encode(ma, mb, e):
        return ma | (mb << na) | (e << (na+nb))
    def key(m):
        return (la[m & ((1<<na)-1)], lb[(m>>na) & ((1<<nb)-1)], m>>(na+nb))
    keys, ranks, ids = [(la[0],lb[0],0)], [0], {(la[0],lb[0],0):0}
    reps = []
    for idx, (i,j,e) in enumerate(keys):
        m = encode(oa[i][0],ob[j][0],e)
        reps.append(m)
        basis = {}
        def reduce(v):
            for p, mult in sorted(basis.items(),reverse=True):
                v ^= mult[(v >> p) & 3]
            return v
        for t in bits(m):
            v = normalize(reduce(points[t]),low)
            if v:
                basis[2*((v.bit_length()-1)//2)] = multiples(v,low)
        assert len(basis) == ranks[idx]
        classes = defaultdict(int)
        for t,v in enumerate(points):
            classes[normalize(reduce(v),low)] |= 1 << t
        assert classes.pop(0,0) == m
        for group in classes.values():
            k = key(m | group)
            if k not in ids:
                ids[k] = len(keys)
                keys.append(k)
                ranks.append(ranks[idx]+1)
            else:
                assert ranks[ids[k]] == ranks[idx]+1

    # Expand every orbit into actual flat masks. For inversion, count literal
    # subset inclusions into each representative, not cover paths.
    levels = defaultdict(list)
    for t,(i,j,e) in enumerate(keys):
        aa = np.asarray(oa[i],dtype=np.uint64)
        bb = np.asarray(ob[j],dtype=np.uint64) << np.uint64(na)
        masks = ((aa[:,None] | bb[None,:]) | np.uint64(e << (na+nb))).ravel()
        levels[ranks[t]].append((masks,np.full(len(masks),t,dtype=np.int32)))
    levels = {k:(np.concatenate([u for u,v in pairs]),
                 np.concatenate([v for u,v in pairs])) for k,pairs in levels.items()}
    mult = [len(oa[i])*len(ob[j]) for i,j,e in keys]
    profile = [len(levels[k][0]) for k in range(a+b+1)]
    assert profile[0] == profile[-1] == 1
    print("actual flats", (a,b,deleted), profile, "orbit count", len(keys), flush=True)
    F = [[1]]
    for t in range(1,len(keys)):
        k = ranks[t]
        outside = ~np.uint64(reps[t])
        counts = defaultdict(int)
        for h in range(k):
            masks, labels = levels[h]
            hist = np.bincount(labels[(masks & outside) == 0])
            counts.update({int(v):int(hist[v]) for v in np.flatnonzero(hist)})
        F.append(coefficient_sum(((ranks[v],n,F[v]) for v,n in counts.items()),k))
    for r in range(7,a+b+1):
        H = coefficient_sum(((k,m,F[t]) for t,(k,m) in enumerate(zip(ranks,mult)) if k<r),
                            r, chow=True)
        print("case", (a,b,deleted,r), "H ascending", H,
              "gamma, degQ, nonzero-sqf-degree, zero, Sturm",certificate(H),flush=True)

for a,b in [(4,4),(4,5)]:
    for deleted in [False,True]:
        explicit(a,b,deleted)
```

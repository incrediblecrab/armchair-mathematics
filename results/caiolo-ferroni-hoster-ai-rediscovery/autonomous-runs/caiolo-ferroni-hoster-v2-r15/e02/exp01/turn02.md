```python
from collections import Counter
from fractions import Fraction
from math import comb, gcd
from random import Random

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()
        m ^= b

def geometry(h):
    levels = [{0}]
    for _ in range(h):
        nxt = set()
        for u in levels[-1]:
            vecs = [0, *bits(u)]
            for v in range(1, 1 << h):
                if not (u >> (v-1)) & 1:
                    nxt.add(u | sum(1 << ((v ^ w)-1) for w in vecs))
        levels.append(nxt)
    spaces = [u for level in levels for u in sorted(level)]
    dim = {u: j for j, level in enumerate(levels) for u in level}
    lower = {u: [v for v in spaces if v != u and (v & u) == v] for u in spaces}
    cuts = {u: [u ^ v for v in lower[u] if dim[v] == dim[u]-1] for u in spaces}
    return levels, spaces, dim, lower, cuts

def reps4(cuts):
    tables = []
    for i in range(4):
        image = []
        for v in range(1, 16):
            if i == 3:
                w = v ^ ((v & 1) << 1)
            else:
                w = v ^ ((3 << i) if ((v >> i) ^ (v >> (i+1))) & 1 else 0)
            image.append(1 << (w-1))
        table = [0]*32768
        for s in range(1, 32768):
            b = s & -s
            table[s] = table[s ^ b] | image[b.bit_length()-1]
        tables.append(table)
    seen, reps = bytearray(32768), {}
    for d in range(32768):
        if seen[d]:
            continue
        seen[d] = 1
        orbit = [d]
        for s in orbit:
            for table in tables:
                t = table[s]
                if not seen[t]:
                    seen[t] = 1
                    orbit.append(t)
        if all(d & c for c in cuts):
            reps[d] = len(orbit)
    assert sum(reps.values()) == sum(all(d & c for c in cuts) for d in range(32768))
    return reps

def sample5(levels, cuts):
    rng = Random(73005)
    full = (1 << 31)-1
    uniform = {full}
    for size in range(5, 31):
        bucket = set()
        while len(bucket) < 6:
            d = sum(1 << i for i in rng.sample(range(31), size))
            if all(d & c for c in cuts):
                bucket.add(d)
        uniform.update(bucket)
    structured = set()
    for _ in range(180):
        removed = 0
        for _ in range(rng.randint(2, 6)):
            j = rng.choice((2, 2, 3, 3, 4))
            removed |= rng.choice(sorted(levels[j]))
        d = full ^ removed
        if all(d & c for c in cuts):
            structured.add(d)
    print("rank-5 sample: uniform incl full, structured, overlap",
          len(uniform), len(structured), len(uniform & structured), flush=True)
    return dict.fromkeys(sorted(uniform | structured), 1)

def classify(d, geo, registry, types):
    _, spaces, dim, lower, cuts = geo
    ids = {}
    for u in spaces:
        if all(d & c for c in cuts[u]):
            counts = Counter(ids[v] for v in lower[u] if v in ids)
            key = dim[u], tuple(sorted(counts.items()))
            if key not in registry:
                registry[key] = len(types)
                types.append(key)
            ids[u] = registry[key]
    return ids[spaces[-1]]

def gamma(H):
    n = len(H)-1
    g = []
    for i in range(n//2+1):
        g.append(H[i] - sum(g[j]*comb(n-2*j,i-j) for j in range(i)))
    assert H == [sum(g[j]*comb(n-2*j,i-j) for j in range(min(i,n-i)+1))
                 for i in range(n+1)]
    return tuple(g)

def calculate(types, h, keep):
    # Evaluate at X and at 1. H(1) < X and nonnegativity certify exact digit decoding.
    kmax, width = 16-h, 192
    X = 1 << width
    geom = [(X**(d+1)-1)//(X-1) for d in range(17)]
    qbin = [[1]]
    for a in range(1, kmax+1):
        prev = qbin[-1]
        qbin.append([1]+[prev[b-1]+(prev[b] << b) for b in range(1,a)]+[1])
    F, result = {}, {}
    for i, (j, proper) in enumerate(types):
        for a in range(kmax+1 if j or keep else 1):
            n = j+a
            if n == 0:
                F[i,a] = 1, 1
                continue
            sx, s1 = [0]*(n+1), [0]*(n+1)
            for child, count in (*proper, (i,1)):
                p = types[child][0]
                bmax = a - (child == i)
                if p == 0 and not keep:
                    bmax = min(bmax, 0)
                for b in range(bmax+1):
                    gap = n-p-b
                    m = (count*qbin[a][b]) << ((a-b)*p)
                    fx, f1 = F[child,b]
                    sx[gap] += m*fx
                    s1[gap] += m*f1
            # F*A=1. Combining F*A=1 with H=F*V shortens [gap+1]_x to [gap]_x.
            signs = [1 if d % 2 else -1 for d in range(n+1)]
            F[i,a] = (sum(signs[d]*sx[d]*geom[d] for d in range(1,n+1)),
                      sum(signs[d]*s1[d]*(d+1) for d in range(1,n+1)))
            if j == h and n >= 9:
                hx = sum(signs[d]*sx[d]*geom[d-1] for d in range(1,n+1))
                h1 = sum(signs[d]*s1[d]*d for d in range(1,n+1))
                assert 0 < h1 < X and 0 < hx < X**n
                H = [(hx >> (z*width)) & (X-1) for z in range(n)]
                assert sum(H) == h1 and H == H[::-1]
                result[i,n] = gamma(H)
    return result

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    d = gcd(*a)
    return [v//d for v in a]

def negrem(a, b):
    a = a[:]
    while len(a) >= len(b):
        shift = len(a)-len(b)
        s, t = abs(b[-1]), a[-1] if b[-1] > 0 else -a[-1]
        g = gcd(s,t)
        s, t = s//g, t//g
        a = [s*v for v in a]
        for i,v in enumerate(b):
            a[i+shift] -= t*v
        a = primitive(a)
    return [-v for v in a]

def variations(values):
    seq = [v > 0 for v in values if v]
    return sum(a != b for a,b in zip(seq,seq[1:]))

def sturm(g):
    p = primitive(list(g))
    deg = len(p)-1
    assert deg > 0 and p[0] != 0
    seq = [p, primitive([i*p[i] for i in range(1,len(p))])]
    while True:
        t = negrem(seq[-2],seq[-1])
        if not t:
            break
        seq.append(t)
    if len(seq[-1]) > 1:
        from sympy import Poly, Symbol, ZZ
        f = Poly.from_list(p[::-1], gens=Symbol("t"), domain=ZZ).sqf_part()
        _, sd, vl, vr = sturm(tuple(map(int,f.all_coeffs()[::-1])))
        return deg, sd, vl, vr
    return (deg, deg, variations(s[-1]*(-1)**(len(s)-1) for s in seq),
            variations(s[0] for s in seq))

def sign_at(p,z):
    a,b = z.numerator,z.denominator
    v,power = p[-1],1
    for c in reversed(p[:-1]):
        power *= b
        v = a*v + power*c
    return (v > 0)-(v < 0)

all_polys = {r:set() for r in range(9,17)}
for h in (4,5):
    geo = geometry(h)
    full = geo[1][-1]
    reps = reps4(geo[-1][full]) if h == 4 else sample5(geo[0],geo[-1][full])
    registry, types = {}, []
    ids = {d:classify(d,geo,registry,types) for d in reps}
    example = sum(1 << (v-1) for v in (6,7,9,11,12,13,14,15)) if h == 4 else full
    exid = classify(example,geo,registry,types)
    print("h, cores, labeled weight, distinct top signatures:",
          h,len(reps),sum(reps.values()),len(set(ids.values())),flush=True)
    for keep in (False,True):
        res = calculate(types,h,keep)
        cache, stats = {}, Counter()
        for d,i in ids.items():
            for r in range(9,17):
                G = res[i,r]
                p = tuple(primitive(list(G)))
                if p not in cache:
                    cache[p] = sturm(p)
                cert = cache[p]
                if cert[1] != cert[2]-cert[3]:
                    print("requires independent verification: h,D,k,keep,G,Sturm",
                          h,list(bits(d)),r-h,keep,G,cert,flush=True)
                    raise SystemExit
                if d == full and keep:
                    assert G[0] == 1 << (r*(r-1)//2)
                all_polys[r].add(p)
                stats[r,cert] += 1
        print("h,keep; (rank,(degree,sqf degree,V-inf,V0)):counts",
              h,keep,dict(sorted(stats.items())),flush=True)
        if h == 4:
            print("eight-point example: k,keep,G,Sturm",
                  5,keep,res[exid,9],sturm(res[exid,9]),flush=True)

grid = sorted({-Fraction(j,16)*Fraction(2)**e for e in range(-16,17) for j in range(16,32)})
for r,polys in all_polys.items():
    d = (r-1)//2
    sep = []
    for z in grid:
        wanted = (-1)**(d-1-len(sep))
        if all(sign_at(p,z) == wanted for p in polys):
            sep.append(z)
            if len(sep) == d-1:
                break
    print("rank, distinct primitive G, common exact interior separators:",
          r,len(polys),[str(z) for z in sep] if len(sep)==d-1 else "not found on grid",
          flush=True)
```

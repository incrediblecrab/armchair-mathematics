```python
from collections import Counter
from fractions import Fraction
from itertools import groupby
from math import comb, gcd
from random import Random

def points(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()
        mask ^= bit

def geometry(h):
    n = 2**h - 1
    levels = [{0}]
    for _ in range(h):
        nxt = set()
        for u in levels[-1]:
            vecs = [0, *points(u)]
            for v in range(1, n + 1):
                if not (u >> (v-1)) & 1:
                    nxt.add(u | sum(1 << ((v ^ w)-1) for w in vecs))
        levels.append(nxt)
    spaces = [u for level in levels for u in sorted(level)]
    dim = {u: j for j, level in enumerate(levels) for u in level}
    lower = {u: [v for v in spaces if v and v != u and (v & u) == v]
             for u in spaces}
    cuts = {u: [u ^ v for v in levels[dim[u]-1] if (v & u) == v]
            for u in spaces if u}
    return levels, spaces, dim, lower, cuts

def flags(D, geo):
    levels, spaces, dim, lower, cuts = geo
    top = spaces[-1]
    if not all(D & c for c in cuts[top]):
        return None
    f = {}
    for u in spaces[1:]:
        if not all(D & c for c in cuts[u]):
            continue
        row = [1] + [0] * ((1 << (dim[u]-1))-1)
        for v in lower[u]:
            if v in f:
                offset = 1 << (dim[v]-1)
                for i, x in enumerate(f[v]):
                    row[offset+i] += x
        f[u] = row
    return tuple(f[top])

def orbit_reps4(geo):
    # Adjacent coordinate swaps and one transvection generate GL(4,2).
    tables = []
    for i in range(4):
        image = []
        for v in range(1, 16):
            if i == 3:
                w = v ^ ((v & 1) << 1)
            else:
                different = ((v >> i) ^ (v >> (i+1))) & 1
                w = v ^ ((3 << i) if different else 0)
            image.append(1 << (w-1))
        table = [0] * 32768
        for s in range(1, 32768):
            b = s & -s
            table[s] = table[s ^ b] | image[b.bit_length()-1]
        tables.append(table)
    seen = bytearray(32768)
    reps = {}
    cuts = geo[-1][32767]
    for D in range(32768):
        if seen[D]:
            continue
        seen[D] = 1
        orbit = [D]
        for s in orbit:
            for table in tables:
                t = table[s]
                if not seen[t]:
                    seen[t] = 1
                    orbit.append(t)
        if all(D & c for c in cuts):
            reps[D] = len(orbit)
    assert sum(reps.values()) == sum(all(D & c for c in cuts) for D in range(32768))
    return reps

def samples5(geo):
    rng = Random(73005)
    levels, spaces, dim, lower, cuts = geo
    full = spaces[-1]
    spanning = lambda D: all(D & c for c in cuts[full])
    masks = {full}
    for size in range(5, 31):
        bucket = set()
        while len(bucket) < 12:
            D = sum(1 << i for i in rng.sample(range(31), size))
            if spanning(D):
                bucket.add(D)
        masks.update(bucket)
    uniform_n = len(masks)
    structured = set()
    for _ in range(500):
        deleted = 0
        for _ in range(rng.randint(2, 6)):
            j = rng.choice((2, 2, 3, 3, 4))
            deleted |= rng.choice(sorted(levels[j]))
        D = full ^ deleted
        if spanning(D):
            structured.add(D)
    print("rank5 sample: unstructured incl full, structured, overlap:",
          uniform_n, len(structured), len(masks & structured), flush=True)
    return {D: 1 for D in sorted(masks | structured)}

def gaussian(a, b):
    num = den = 1
    for j in range(b):
        num *= (1 << (a-j))-1
        den *= (1 << (b-j))-1
    assert num % den == 0
    return num // den

def gamma(H):
    n = len(H)-1
    g = []
    for i in range(n//2+1):
        g.append(H[i] - sum(g[j]*comb(n-2*j, i-j) for j in range(i)))
    assert all(H[i] == sum(g[j]*comb(n-2*j, i-j)
                           for j in range(min(i, n-i)+1)) for i in range(n+1))
    return tuple(g)

def chain_table(h, J, keep):
    # Restrict the projection to one fixed chain with intermediate ranks J.
    # Compute F=A^{-1} by F*A=1, and H=F*V. Store all eight kernel dimensions.
    dims = [0] + [j for j in range(1, h) if J & (1 << (j-1))] + [h]
    kmax = 16-h
    choose = {(a,b): gaussian(a,b) for a in range(kmax+1) for b in range(a+1)}
    F = {}
    output = {}
    for j in dims:
        for a in range(kmax+1 if j or keep else 1):
            n = j+a
            if n == 0:
                F[0,0] = [1]
                continue
            row = [0]*(n+1)
            tail = [0]*(n+1) if j == h and n >= 9 else None
            for (p,b), prev in F.items():
                if b > a:
                    continue
                gap = n-p-b
                m = choose[a,b] << ((a-b)*p)
                s = -m if gap % 2 else m
                window = 0
                for i in range(n+1):
                    if i < len(prev):
                        window += prev[i]
                    if 0 <= i-gap-1 < len(prev):
                        window -= prev[i-gap-1]
                    row[i] -= s*window
                if tail is not None:
                    for i, val in enumerate(prev):
                        tail[i+gap] += s*val
            F[j,a] = row
            if tail is not None:
                H = [x+y for x,y in zip(row, tail)]
                assert H[-1] == 0
                output[n] = gamma(H[:-1])
    return output

def columns(h, keep):
    tables = [chain_table(h, J, keep) for J in range(1 << (h-1))]
    out = {}
    for r in range(9,17):
        cols = [tab[r] for tab in tables]
        # Inclusion-exclusion requires visiting every intermediate projection.
        for j in range(h-1):
            bit = 1 << j
            for J in range(len(cols)):
                if J & bit:
                    cols[J] = tuple(x-y for x,y in zip(cols[J], cols[J ^ bit]))
        out[r] = tuple(zip(*cols))
    return out

def primitive(v):
    while v and not v[-1]:
        v.pop()
    if not v:
        return v
    d = gcd(*v)
    return [x//d for x in v] if d != 1 else v

def negative_remainder(a, b):
    # Each elimination scales the rational remainder by a POSITIVE number.
    a = a[:]
    while len(a) >= len(b):
        shift = len(a)-len(b)
        s, t = abs(b[-1]), a[-1] if b[-1] > 0 else -a[-1]
        c = gcd(s,t)
        s, t = s//c, t//c
        a = [s*x for x in a]
        for i, x in enumerate(b):
            a[i+shift] -= t*x
        a = primitive(a)
    return [-x for x in a]

def variations(values):
    signs = [x > 0 for x in values if x]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def sturm(g):
    p = primitive(list(g))
    deg = len(p)-1
    assert p[0] != 0
    chain = [p]
    if deg:
        chain.append(primitive([i*p[i] for i in range(1,len(p))]))
        while True:
            rem = negative_remainder(chain[-2], chain[-1])
            if not rem:
                break
            chain.append(rem)
        if len(chain[-1]) > 1:
            from sympy import Poly, Symbol, ZZ
            f = Poly.from_list(p[::-1], gens=Symbol("t"), domain=ZZ).sqf_part()
            _, sfdeg, vl, vr = sturm(tuple(map(int, f.all_coeffs()[::-1])))
            return deg, sfdeg, vl, vr
    return (deg, deg, variations(c[-1]*(-1)**(len(c)-1) for c in chain),
            variations(c[0] for c in chain))

def dotcols(alpha, cols):
    return tuple(sum(a*b for a,b in zip(alpha, col)) for col in cols)

byrank = {r: set() for r in range(9,17)}
for h in (4,5):
    geo = geometry(h)
    reps = orbit_reps4(geo) if h == 4 else samples5(geo)
    print("core rank, cores, total weight:", h, len(reps), sum(reps.values()), flush=True)
    alphas = {D: flags(D, geo) for D in reps}
    assert None not in alphas.values()
    print("distinct core flag vectors:", len(set(alphas.values())), flush=True)
    for keep in (False, True):
        cols = columns(h, keep)
        summary = Counter()
        cache = {}
        for D, alpha in alphas.items():
            for r in range(9,17):
                key = (alpha, r)
                if key not in cache:
                    G = dotcols(alpha, cols[r])
                    cert = sturm(G)
                    cache[key] = (G, cert)
                    byrank[r].add(tuple(primitive(list(G))))
                else:
                    G, cert = cache[key]
                deg, sfdeg, vl, vr = cert
                if sfdeg != vl-vr:
                    print("SCREEN FAILURE h,D,k,keep,G,Sturm:",
                          h, list(points(D)), r-h, keep, G, cert, flush=True)
                    raise SystemExit
                summary[r, cert] += 1
                if D == geo[1][-1] and keep:
                    assert G[0] == 1 << (r*(r-1)//2)
        print("h,keep,(r,(deg,sqfdeg,V-inf,V0)):counts",
              h, keep, dict(sorted(summary.items())), flush=True)
        if h == 4:
            D = sum(1 << (v-1) for v in (6,7,9,11,12,13,14,15))
            G = dotcols(flags(D,geo), cols[9])
            print("asymmetric eight-point example r=9, keep,G,Sturm:",
                  keep, G, sturm(G), flush=True)

def value_sign(g, z):
    a, b = z.numerator, z.denominator
    v, power = g[-1], 1
    for c in reversed(g[:-1]):
        power *= b
        v = a*v + power*c
    return (v > 0)-(v < 0)

grid = sorted({-Fraction(j,16)*Fraction(2)**e for j in range(16,32)
               for e in range(-20,21)})
for r, polys in byrank.items():
    d = (r-1)//2
    signed = []
    for z in grid:
        sign = None
        for g in polys:
            v = value_sign(g,z)
            if not v or (sign is not None and sign != v):
                break
            sign = v
        else:
            signed.append((sign,z))
    blocks = [(s, min((z for _,z in group), key=lambda z: abs(z.numerator)+z.denominator))
              for s, group in groupby(signed, key=lambda pair: pair[0])]
    if [s for s,_ in blocks] == [(-1)**(d-i) for i in range(d+1)]:
        print("common interior separators (-inf and 0 implicit), rank, distinct primitive G:",
              r, len(polys), [str(z) for _,z in blocks[1:-1]], flush=True)
    else:
        print("common grid sign blocks, rank:", r, [(s,str(z)) for s,z in blocks], flush=True)
```

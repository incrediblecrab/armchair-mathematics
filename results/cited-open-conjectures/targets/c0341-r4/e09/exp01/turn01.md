```python
from itertools import combinations, permutations, product
from fractions import Fraction
from math import gcd
import base64, zlib, json

# Exact dual of the 16-mask mass LP. Each ray is a quadratic polynomial
# nonnegative on all masks. Split by signs of pair coefficients so maximizing
# a polynomial over a box of allowed overlaps is linear within each cone.
pairs = list(combinations(range(4), 2))
mons = [0] + [1 << i for i in range(4)] + [(1 << i) | (1 << j) for i, j in pairs]
perms = [tuple(pairs.index(tuple(sorted((p[i], p[j])))) for i, j in pairs)
         for p in permutations(range(4))]

def canonical(v):
    return min(tuple(v[i] for i in p) for p in perms)

def clip(rays, values, k):
    pos = [i for i, v in enumerate(values) if v > 0]
    neg = [i for i, v in enumerate(values) if v < 0]
    bit = 1 << k
    out = [(r, a | (bit if v == 0 else 0))
           for (r, a), v in zip(rays, values) if v >= 0]
    inc = [sum(1 << i for i, (_, a) in enumerate(rays) if a >> j & 1)
           for j in range(k)]
    for i in pos:
        r, a = rays[i]
        for j in neg:
            s, b = rays[j]
            common = a & b
            if common.bit_count() < 9:  # adjacent rays share rank 11-2
                continue
            ij = (1 << i) | (1 << j)
            face = (1 << len(rays)) - 1
            rest = common
            while rest and face != ij:
                lowbit = rest & -rest
                face &= inc[lowbit.bit_length() - 1]
                rest -= lowbit
            if face == ij:
                t = tuple(values[i]*y - values[j]*x for x, y in zip(r, s))
                g = gcd(*t)
                out.append((tuple(x//g for x in t), common | bit))
    assert len({r for r, _ in out}) == len(out)
    return out

# Evaluations on masks of sizes 0,1,2 are independent coordinates.
rays = []
for j, b in enumerate(mons):
    r = tuple((-1)**(m.bit_count()-b.bit_count()) if m & b == b else 0
              for m in mons)
    rays.append((r, ((1 << 11)-1) ^ (1 << j)))
evals = [tuple(int(m & a == m) for m in mons) for a in range(16)]
for k, a in enumerate((a for a in range(16) if a not in mons), 11):
    rays = clip(rays, [sum(x*y for x, y in zip(r, evals[a])) for r, _ in rays], k)
print("unrestricted mask-cone facets:", len(rays))
assert len(rays) == 56

strongest = {}
sizes = []
for signs in product((-1, 1), repeat=6):
    if signs != canonical(signs):
        continue
    rs = rays
    for j, sign in enumerate(signs):
        rs = clip(rs, [sign*r[5+j] for r, _ in rs], 16+j)
    sizes.append(len(rs))
    for r, _ in rs:
        assert all(sum(x*y for x, y in zip(r, row)) >= 0 for row in evals)
        v = r[5:]
        assert all(x*s >= 0 for x, s in zip(v, signs))
        c = 11*r[0] + 5*sum(r[1:5])
        if c + 5*sum(min(0, x) for x in v) >= 0:
            continue  # automatic even at the worst point of [0,5]^6
        g = gcd(*v)
        key = canonical(tuple(x//g for x in v))
        val = Fraction(c, g)
        if key not in strongest or val < strongest[key]:
            strongest[key] = val

# Row (C,a0,...,a5) means C + sum ai*zi >= 0, with each zi
# chosen at the favorable end of its interval for this row.
rows = sorted((c.numerator,) + tuple(x*c.denominator for x in v)
              for v, c in strongest.items())
expanded = {(r[0],) + tuple(r[1+i] for i in p) for r in rows for p in perms}
print("rays in the 11 sign-orbit representatives:", sizes)
print("nontrivial row orbits / labeled rows:", len(rows), len(expanded))
if len(rows) <= 100:
    print("orbit representatives:", rows)
else:
    print("zlib/base85 orbit representatives:",
          base64.b85encode(zlib.compress(json.dumps(rows).encode(), 9)).decode())
```

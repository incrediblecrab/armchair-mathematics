```python
from collections import Counter
from itertools import combinations
from hashlib import sha256
from random import Random

def rot(x, t, n):
    return ((x << t) & ((1 << n) - 1)) | (x >> (n - t))

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def affine_orbit(D, n):
    from math import gcd
    return {rot(sum(1 << ((a*i) % n) for i in bits(D)), t, n)
            for a in range(1, n) if gcd(a, n) == 1 for t in range(n)}

def rowspace(rows):
    C = [0]
    for r in rows:
        C += [u ^ r for u in C]
    assert len(set(C)) == len(C)
    return C

def dual(rows, n):
    piv = {}
    for u in rows:
        for j in sorted(piv):
            if (u >> j) & 1:
                u ^= piv[j]
        assert u
        j = next(bits(u))
        for i in piv:
            if (piv[i] >> j) & 1:
                piv[i] ^= u
        piv[j] = u
    out = [(1 << f) | sum(((u >> f) & 1) << j for j,u in piv.items())
           for f in range(n) if f not in piv]
    assert all((u & v).bit_count() % 2 == 0 for u in rows for v in out)
    return out

def audit(n, D, rows, period):
    C = rowspace(rows)
    assert len(C) == 1 << D.bit_count()
    assert {rot(u, period, n) for u in C} == set(C)
    z = Counter(rot(u, t, n) for u in C for t in range(period))
    assert z[0] == period and all(z[rot(u, 1, n)] == v for u,v in z.items())
    for t in range(n):
        E = rot(D, t, n)
        bins = Counter()
        for u,v in z.items():
            bins[u & E] += v
        assert len(bins) == len(C) and set(bins.values()) == {period}
    return sorted(Counter(z.values()).items()), n*len(C)

# Close the single remaining n=27 affine/complement class. The code
# consists of u[3*j+r] = f(j) XOR g(r), normalized by f(0)=0.
n, D = 27, 19173967
U = (1 << n) - 1
orb = affine_orbit(D, n)
mass = len(orb | {U ^ v for v in orb})
assert mass == 486
rows = [7 << (3*j) for j in range(1,9)]
rows += [sum(1 << i for i in range(r,n,3)) for r in range(3)]
for E,R in ((D,rows),(U ^ D,dual(rows,n))):
    hist,checks = audit(n,E,R,3)
    print("closed n=27 class: mask, size, rows, numerator histogram for q=z/3,"
          " exact projection equations:", E,E.bit_count(),R,hist,checks,flush=True)
print("n=27 labeled masks certified including previous run:",134217242+mass,flush=True)

# Reaudit the originally requested n=17 cases, checking every pattern on
# every shift, not just ranks. Try denominator-one cyclic witnesses first.
n, d = 17, 8
U = (1 << n) - 1
def rem(a,b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a
generators = [g for g in range(1 << (n-d),1 << (n-d+1))
              if rem((1 << n)|1,g) == 0]
cyclic = [(g,[g << i for i in range(d)]) for g in generators]

def greedy(D):
    rng = Random(D)
    roots = list(bits(D))
    outside = list(bits(U ^ D))
    masks = [rot(D,t,n) for t in range(n)]
    for trial in range(1,1001):
        rng.shuffle(outside)
        spans = [{0} for _ in masks]
        col = [0]*n
        for i in roots + outside:
            relevant = [s for s,m in zip(spans,masks) if (m >> i) & 1]
            if i in roots:
                v = 1 << roots.index(i)
            else:
                forbidden = set.union(*relevant)
                allowed = [x for x in range(1,1 << d) if x not in forbidden]
                if not allowed:
                    break
                v = rng.choice(allowed)
            col[i] = v
            for s in relevant:
                s.update([x ^ v for x in s])
        else:
            assert all(len(s) == 1 << d for s in spans)
            return [sum(((c >> j) & 1) << i for i,c in enumerate(col)) for j in range(d)]
    raise AssertionError(("unresolved",D))

remaining = {sum(1 << i for i in I) for I in combinations(range(n),d)}
stats, digest, checks, labeled, examples = Counter(), sha256(), 0, 0, {}
while remaining:
    D = min(remaining)
    orb = affine_orbit(D,n)
    assert orb <= remaining
    remaining -= orb
    labeled += 2*len(orb)
    for g,rows in cyclic:
        if len({u & D for u in rowspace(rows)}) == 1 << d:
            den = 1
            break
    else:
        g,rows,den = 0,greedy(D),n
    stats[den] += 1
    other = dual(rows,n)
    for E,R in ((D,rows),(U ^ D,other)):
        hist,count = audit(n,E,R,den)
        checks += count
        digest.update(repr((E,R,den,hist)).encode("ascii") + b"\n")
        if den not in examples and len(affine_orbit(255,n) & {D}) == 0:
            examples[den] = (E, R, hist, count)
assert sum(stats.values()) == 95 and labeled == 48620 and checks == 1240320
print("n=17 cyclic generator polynomials as bitmasks:",generators)
print("paired classes by witness denominator, labeled masks, exact sums, digest:",
      sorted(stats.items()),labeled,checks,digest.hexdigest())
print("noninterval examples by denominator: (D mask, generator rows, numerator histogram, checks):",
      examples)
```

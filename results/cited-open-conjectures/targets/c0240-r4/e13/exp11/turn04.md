```python
from collections import Counter
from itertools import combinations
from math import gcd

def submasks(x):
    y = x
    while True:
        yield y
        if not y:
            return
        y = (y-1) & x

# Independent seed census: partition all 2^39 holes by their occupied residues,
# without choosing a witness pair or subtracting the single-residue weights.
v, m, L = 13, 3, (0, 1, 3, 9)
off = [sum(1 << ((r+a) % v) for a in L if a) for r in range(v)]
hist = Counter()
for A in range(1 << v):
    possible = sum(1 << r for r in range(v) if not (A & off[r]))
    E, C = possible & ~A, possible & A
    for J in submasks(C):
        # Weight per fixed set of singleton labels on J.
        hist[E, J] += 7**(A & ~C).bit_count() * 4**(C ^ J).bit_count()
mass = Counter()
for (E, J), w in hist.items():
    mass[(E | J).bit_count()] += w * m**J.bit_count()
assert sum(mass.values()) == 1 << 39
assert sum(mass[k] for k in mass if k >= 2) == 181613433
assert (hist[1, 0], hist[0, 1]) == (125160994, 127643866)
for r in range(v):
    star = sum(w * (m**J.bit_count() if E >> r & 1 else
                    m**(J.bit_count()-1) if J >> r & 1 else 0)
               for (E, J), w in hist.items())
    assert star == 1 << 28
print("seed exact masses by number of witness residues:", sorted(mass.items()))

# Find a short list of moduli covering ALL exceptional punctured classes
# at each (q,m). Recompute the classes from normalized difference sets.
def classes(q):
    v = q*q+q+1
    units = [u for u in range(1, v) if gcd(u, v) == 1]
    reps = set()
    def visit(L, used):
        if len(L) == q+1:
            assert len(used) == v-1
            for p in L:
                reps.add(min(tuple(sorted((u*(x-p)) % v for x in L if x != p))
                             for u in units))
            return
        for x in range(L[-1]+1, v-(q-len(L))):
            new = {(a-b) % v for y in L for a,b in ((x,y),(y,x))}
            if len(new) == 2*len(L) and used.isdisjoint(new):
                visit(L+(x,), used | new)
    visit((0,1), {1,v-1})
    return sorted(reps)

def powers(n, f):
    top = 1 << (f.bit_length()-1)
    p = [1]
    for _ in range(1, n):
        a = p[-1] << 1
        p.append(a ^ f if a & top else a)
    return p

def basis(p, pos):
    piv = {}
    for i in pos:
        a = p[i]
        while a:
            j = a.bit_length()
            if j not in piv:
                piv[j] = a
                break
            a ^= piv[j]
        if not a:
            return False
    return True

for q in range(2, 8):
    reps = classes(q)
    print("q", q, "ordered representatives", reps, flush=True)
    if not reps:
        continue
    for m in ((1,2) if q <= 3 else (1,)):
        v = q*q+q+1
        n = v*m
        blocks = [tuple(i for i in range(1,n) if i % v in (0,*C)) for C in reps]
        d = len(blocks[0])
        units = [u for u in range(1,n) if gcd(u,n) == 1]
        patterns = {}
        for j, B in enumerate(blocks):
            for u in units:
                a = sorted(u*b % n for b in B)
                patterns[j,u] = [tuple(sorted((b-s) % n for b in a)) for s in a]
        full = (1 << len(reps))-1
        cover = {0: ()}
        for f in range((1 << d)+1, 2 << d, 2):
            p = powers(n,f)
            good = {}
            for j in range(len(reps)):
                for u in units:
                    if all(basis(p, pat) for pat in patterns[j,u]):
                        good[j] = u
                        break
            mask = sum(1 << j for j in good)
            for old, cert in list(cover.items()):
                new = old | mask
                if new not in cover or len(cover[new]) > len(cert)+1:
                    cover[new] = cert+((f, good),)
            if full in cover and len(cover[full]) == 1:
                break
        cert = []
        for j, B in enumerate(blocks):
            f,u = next((f,g[j]) for f,g in cover[full] if j in g)
            p = powers(n,f)
            # Directly check every nonempty XOR on EVERY actual translate.
            for t in range(n):
                vals = {0}
                for b in B:
                    col = p[(u*((b+t) % n)) % n]
                    vals |= {x ^ col for x in vals}
                assert len(vals) == 1 << d
            cert.append((hex(f),u))
        print("q,m", (q,m), "verified (f,u) in representative order:", cert, flush=True)
```

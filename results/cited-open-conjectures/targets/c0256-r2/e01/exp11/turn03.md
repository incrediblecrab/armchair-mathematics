```python
from collections import Counter
from functools import lru_cache

N, q, M, target = 256, 8, 32, 161
full = (1 << M) - 1

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mask(xs):
    m = 0
    for x in xs:
        m |= 1 << x
    return m

def minus(m,x,n):
    return (m >> x) | ((m & ((1 << x)-1)) << (n-x))

def free(m,n):
    # For fixed first generator x, B=A intersect (A-x) must be sum-free.
    for x in bits(m):
        b = m & minus(m,x,n)
        if any(b & minus(b,y,n) for y in bits(b)):
            return False
    return True

def scale(m,u,n):
    return mask((u*x)%n for x in bits(m))

# Generate the distinct retained boxes, caching their translation classes.
bases = {0}
for h in range(1,M+1):
    for d in range(1,M+1):
        for l in range(1,min(d,M-d*(h-1))+1):
            m = mask(i+d*j for i in range(l) for j in range(h))
            assert m.bit_count() == l*h
            bases.add(m)
templates = {min(minus(g,a,M) for a in range(M))
             for m in bases for u in range(1,M,2) for g in [scale(m,u,M)]}

def rectsig(p):
    # Bit (x,y) means that some translate of {0,x,y,x+y} lies in p.
    rows = 0
    for x in range(M):
        b = p & minus(p,x,M)
        row = full if b.bit_count()>M//2 else mask(y for y in range(M) if b & minus(b,y,M))
        rows |= row << (x*M)
    return rows

def schursig(f):
    return sum((f & minus(f,x,M)) << (x*M) for x in bits(f))

classes = []
catalog = set()
for p in templates:
    shifts = {minus(p,a,M) for a in range(M)}
    catalog.update(shifts)
    classes.append((p.bit_count(), rectsig(p), shifts))
print("N, retained masks, translation classes:",N,len(catalog),len(classes),flush=True)

# E,D,F are the 2-,4-,8-divisible parts divided by 2,4,8.
# |S| <= n/2 + |S intersect 4Z_n| from the repeated-generator cubes.
# Proposition 2 requires |E|>=76, so |D|>=33 and |F|>=12.
emin = target-N//3
dmin = target-N//2
fmin = emin-N//4
fseen, dreps = set(), {}
profile = Counter()
stages = Counter()
for f in catalog:
    k = f.bit_count()
    if k<fmin or f in fseen:
        continue
    orb = {scale(f,u,M) for u in range(1,M,2)}
    fseen.update(orb)
    if not free(f,M):
        continue
    w = len(orb)
    stages["cube-free F"] += w
    sf = schursig(f)
    good = [(size,shifts) for size,sig,shifts in classes if not sf & sig]
    ucap = max(size for size,_ in good)
    # Every other lane must avoid every translated F-Schur parallelogram.
    if k+7*ucap<target:
        continue
    stages["F surviving seven-lane bound"] += w
    lf = mask(2*x for x in bits(f))
    for size,shifts in good:
        if k+size<dmin or k+size+6*ucap<target:
            continue
        for g in shifts:
            # D=2F union (2G+1). Prune the (x,x,x) odd generators first.
            if any((f>>((2*x+1)%M)&1) and (g>>((3*x+1)%M)&1) for x in bits(g)):
                continue
            d = lf | mask(2*x+1 for x in bits(g))
            if not free(d,2*M):
                continue
            profile[k,size,ucap] += w
            rep = min(scale(d,u,2*M) for u in range(1,2*M,2))
            dreps[rep] = ucap
print("minimum E,D,F:",emin,dmin,fmin)
print("necessary-filter counts:",dict(stages))
print("D survivors (F size, G size, other single-lane cap) -> actual cores:",
      sorted(profile.items()))
print("D unit orbits:",len(dreps),flush=True)

# Bound all three remaining cosets modulo 4 simultaneously. Each has
# coordinates O subset Z64 avoiding the translates of D-Schur parallelograms.
# Translation lets the larger of its two Z32 fibers be the even fiber, in
# canonical translated position. Check both fibers against the box catalog.
# First use necessary size; then check every remaining parallelogram exactly.
def accepts(d,o):
    for x in bits(d):
        b = o & minus(o,x,2*M)
        for y in bits(d & minus(d,x,2*M)):
            if b & minus(b,y,2*M):
                return False
    return True

@lru_cache(None)
def lift(p):
    return mask(2*x for x in bits(p))

def possible(d):
    k = d.bit_count()
    # At least one of the three cosets reaches this size, and the 2 mod 4
    # coset must also reach emin-k. These cosets have identical relaxations.
    need = max((target-k+2)//3,emin-k)
    f = mask(i for i in range(M) if d>>(2*i)&1)
    sf = schursig(f)
    rows = sorted([(s,gs) for s,sig,gs in classes if not sig & sf],
                  key=lambda p:-p[0])
    for s,gs in rows:
        if 2*s<need:
            break
        left = lift(min(gs))
        for t,hs in rows:
            if s+t<need:
                break
            if t>s:
                continue
            for h in hs:
                if accepts(d,left | (lift(h)<<1)):
                    return True
    return False

# Emit a usable partial result even if the core list is exceptionally large.
passed = Counter()
limit = min(300,len(dreps))
for d in sorted(dreps)[:limit]:
    if possible(d):
        passed[d.bit_count()] += 1
print("two-box coset test: orbits tested, surviving by D size, untested:",
      limit,sorted(passed.items()),len(dreps)-limit,flush=True)
```

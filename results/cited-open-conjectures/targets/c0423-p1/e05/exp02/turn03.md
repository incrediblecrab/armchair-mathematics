```python
from fractions import Fraction as F
from math import isqrt
import numpy as np
from sympy import factorint, isprime, primerange

# Exhaust the same p-interval at every cutoff, so larger CRT moduli do not
# automatically move the sample to larger discriminants.
lo, hi = 10_000_001, 100_000_001
progressions = {}
ro = rc = 431
M = 840
for q in primerange(11, 24):
    points = 1 + sum((y*y + x*y + y - x**3 - x*x + 3*x - 1) % q == 0
                     for x in range(q) for y in range(q))
    a = q + 1 - points
    local = lambda s: F((q-s)**2, q*(q+1-a*s))
    s = 1 if local(1) > local(-1) else -1
    assert (s == 1) == (a >= 3)
    def extend(r, sign):
        u = next(j for j in range(1, q)
                 if pow((-8*j) % q, (q-1)//2, q) == sign % q)
        return r + M*(((u-r)*pow(M, -1, q)) % q)
    ro, rc = extend(ro, s), extend(rc, -1)
    M *= q
    progressions[q] = ro, rc, M

base, _, step = progressions[11]
first = base + ((lo-base)//step + 1)*step
ps = [p for p in range(first, hi+1, step) if isprime(p)]
ts = np.array([2*p for p in ps], dtype=np.int64)
tmax = int(ts[-1])
print("complete B=11 cohort: count, first/last p", len(ps), ps[0], ps[-1], flush=True)

# Reduced [a,2k,c] of discriminant -4t have -a < 2k <= a and
# a | (k^2+t), with t >= a^2-k^2. Equality would give t=2 mod 4
# as a difference of squares, impossible. Primitivity follows from -4t
# being fundamental. Batch these exact counts over the sorted t values.
hs = np.zeros(len(ps), dtype=np.int64)
span = 2*tmax + 1
for a in range(1, isqrt(4*tmax//3)+1):
    k = np.arange(-((a-1)//2), a//2+1, dtype=np.int64)
    k2 = k*k
    residue = (-k2) % a
    counts = np.bincount(residue, minlength=a)
    full = int(ts.searchsorted(a*a))
    hs[full:] += counts[ts[full:] % a]
    part = int(ts.searchsorted(a*a - (a//2)**2))
    if part < full:
        T = ts[part:full]
        R = T % a
        keys = np.sort(residue*span + (a*a-k2))
        before = counts.cumsum()-counts
        hs[part:full] += keys.searchsorted(R*span+T, side="right") - before[R]

# Every m=t-25w^2 is 2 mod 5, so both two-square coordinates are
# nonzero and congruent to +/-1 mod 5. Tabulate r2(m)/4 exactly.
assert 2*isqrt(tmax//2) < 65535
r24 = np.zeros(tmax//5+1, dtype=np.uint16)
u = np.arange(1, isqrt(tmax)+1, dtype=np.int64)
sq = u[(u%5 == 1) | (u%5 == 4)]**2
for i in range(int(sq.searchsorted(tmax//2, side="right"))):
    s = int(sq[i])
    end = int(sq.searchsorted(tmax-s, side="right"))
    r24[(2*s)//5] += 1
    r24[(s+sq[i+1:end])//5] += 2
wsq = 25*np.arange(isqrt(tmax)//5+1, dtype=np.int64)**2
rows = {}
for p, h in zip(ps, map(int, hs)):
    t = 2*p
    cs = r24[(t-wsq[:wsq.searchsorted(t, side="right")])//5]
    rf = 4*(2*int(cs.sum())-int(cs[0]))
    assert h > 0 and rf % 16 == 0
    S = 1-F(5*rf, 12*h)
    rows[p] = S, p, h, rf, F(5*rf-12*h, 16)

for p,h,rf in [(11_448_791,1340,2912), (22_222_631,2084,4752),
               (61_261_631,3368,7440), (36_359_831,2644,6080)]:
    assert rows[p][2:4] == (h,rf)

def witness(p):
    t = 2*p
    for w in range(isqrt(t)//5+1):
        m = t-25*w*w
        if not r24[m//5]:
            continue
        for u in range(1,isqrt(m//2)+1):
            v = isqrt(m-u*u)
            if v*v != m-u*u:
                continue
            if u%2 == 0:
                u,v = v,u
            u = u if u%5 == 1 else -u
            v = v if v%5 == 1 else -v
            x,y,z = (u-1)//10,(v+5*w-1)//10,(v-5*w-1)//10
            n = (p-1)//10
            assert x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2 == n
            return n,x,y,z,w
        raise AssertionError("positive slice had no witness")
    return None

print("best row format: signed score, p, h, rf, b", flush=True)
for B,(ro,rc,M) in progressions.items():
    for label,r in ([("optimized",ro)] if ro==rc else [("optimized",ro),("all-minus",rc)]):
        group = sorted((rows[p] for p in ps if p%M == r), reverse=True)
        if not group:
            print(B,label,"count 0",flush=True)
            continue
        best = group[0]
        print(B,label,"count",len(group),"positive/zero/negative scores",
              tuple(sum(((v[0]>0)-(v[0]<0)) == s for v in group) for s in (1,0,-1)),
              "score range",str(group[-1][0]),str(best[0]),
              "min rf",min(v[3] for v in group),
              "best",*(str(x) for x in best),
              "P witness (n,x,y,z,w)",witness(best[1]),flush=True)

misses = [p for p in ps if rows[p][3] == 0]
print("misses in complete base cohort:",misses,flush=True)
for p in misses:
    obs = [next(q for q,e in factorint(2*p-25*w*w).items() if q%4==3 and e%2)
           for w in range(isqrt(2*p)//5+1)]
    print("certificate n,p,obstructing primes in order starting at w=0:",(p-1)//10,p,obs)
```

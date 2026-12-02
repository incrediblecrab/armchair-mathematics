```python
from itertools import product
from math import comb
from fractions import Fraction
from functools import cache

# Ascending gamma coefficients, indexed by the number of marked whole lines.
# d = 12 - rk_P(F); d=0 denotes the unmodified base.
C = {
0: [(165,63722,1239001,3127382,631621),(120,37367,650753,1512086,284648),
    (84,21391,335767,722294,127516),(56,11891,169708,340347,56716),
    (35,6371,83693,157848,25007),(20,3253,40035,71822,10908),
    (10,1553,18401,31904,4694)],
1: [(-45,-18418,-372794,-972093,-201939),(-36,-11623,-207992,-494010,-94737),
    (-28,-7211,-114612,-249124,-44359),(-21,-4383,-62294,-124632,-20725),
    (-15,-2598,-33342,-61831,-9659),(-10,-1492,-17537,-30402,-4489)],
2: [(-9,-3980,-85343,-233367,-50521),(-8,-2717,-50666,-124485,-24568),
    (-7,-1837,-29846,-66094,-11953),(-6,-1228,-17440,-34940,-5818),
    (-5,-810,-10107,-18397,-2833),(-4,-526,-5809,-9651,-1380)],
3: [(-1,-494,-11616,-34304,-7936),(-1,-367,-7344,-19136,-3968),
    (-1,-272,-4620,-10628,-1984),(-1,-201,-2891,-5878,-992),
    (-1,-148,-1799,-3238,-496)]
}

# Split each line into two base labels and m_i-2 extra labels. Expand G
# as a sum over a subset of k marked lines, with one specified extra
# label on each. In a contributing F every marked line must be whole
# (using that monomial variable) or the specified singleton; all other
# singleton labels must be base labels. Encode F by its omissions from
# a 12-point Boolean model: an unmarked line has its two base points;
# on a marked line the specified point is compulsory and the other
# formal point is optional. This preserves ranks of pairwise meets.
# The omission sets therefore lie on k marked and 12-2k unmarked
# optional points and must have pairwise union at least 5.
def plus(a,b,n=1):
    return tuple(x+n*y for x,y in zip(a,b))

@cache
def triple_profiles(a,b):
    # A relaxation of all partial Steiner triple systems on a red and
    # b blue points. n_s counts triples with s red points.
    if a+b < 3:
        return [(0,0,0,0)]
    caps = (comb(a,2),a*b,comb(b,2),a*((a+b-1)//2),b*((a+b-1)//2))
    costs = [(comb(s,2),s*(3-s),comb(3-s,2),s,3-s) for s in range(4)]
    ranges = []
    for s,cs in enumerate(costs):
        mx = min(c//u for c,u in zip(caps,cs) if u)
        ranges.append(range(1+(mx if s<=a and 3-s<=b else 0)))
    return [ns for ns in product(*ranges)
            if all(sum(n*c[j] for n,c in zip(ns,costs))<=v
                   for j,v in enumerate(caps))]

samples = {}
def store(q,profile):
    samples.setdefault(q,profile)

for k in range(7):
    h = 12-2*k
    base = C[0][k]
    before = len(samples)
    for s in range(2):
        if s<=k and 1-s<=h:
            store(plus(base,C[1][k-s]),(k,1,s,()))
    for d in (0,2):
        for s in range(d+1):
            if s>k or d-s>h:
                continue
            q0 = plus(base,C[2][k-s]) if d else base
            for ns in triple_profiles(k-s,h-(d-s)):
                q = q0
                for j,n in enumerate(ns):
                    if n:
                        q = plus(q,C[3][k-j],n)
                store(q,(k,d,s,ns))
    print("marked",k,"new coefficient quartics",len(samples)-before)

def ev(q,x):
    a,b = x.numerator,x.denominator
    return sum(v*a**j*b**(4-j) for j,v in enumerate(q))

for idx in (4,0):
    q = min(samples,key=lambda q:q[idx])
    print("coefficient minimum",idx,q[idx],samples[q],q)

grid = sorted({Fraction(-a,b) for a in range(1,17) for b in range(1,129)})
runs = []
for x in grid:
    weights = tuple(x.numerator**j*x.denominator**(4-j) for j in range(5))
    lo,hi = 1,-1
    for q in samples:
        v = sum(a*b for a,b in zip(q,weights))
        lo,hi = min(lo,v),max(hi,v)
        if lo<0<hi:
            break
    sign = 1 if lo>=0 else -1 if hi<=0 else 0
    if not runs or runs[-1][0]!=sign:
        runs.append([sign,x,x])
    else:
        runs[-1][2]=x
print("GRID COMMON WEAK SIGN RUNS",runs)
for x,sgn in [(Fraction(-1),-1),(Fraction(-1,4),1),(Fraction(-1,32),-1),
              (Fraction(-2),-1),(Fraction(-1,3),1),(Fraction(-1,24),-1)]:
    q = min(samples,key=lambda q:sgn*ev(q,x))
    print("signed minimum",x,sgn*ev(q,x),samples[q],q)
print("TOTAL RELAXED COEFFICIENT QUARTICS",len(samples))
```

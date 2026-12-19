```python
from math import comb
from sympy import primerange
import shutil, importlib.util

print("engines", [(s,shutil.which(s)) for s in ("c++","g++","clang++")],
      [(s,importlib.util.find_spec(s) is not None) for s in ("numba","cffi","fpylll")])

def interval(a,b):
    return ((1 << (b-a+1))-1) << a if a <= b else 0

def prime_support(n,p):
    m = n-3
    mask, place = 1, 1
    while m:
        m,d = divmod(m,p)
        mask = sum(mask << (j*place) for j in range(d+1))
        place *= p
    return mask | mask<<1 | mask<<2 | mask<<3

def seeded(n):
    k = interval(0,n-8147) | interval(8147,n) | interval(4111,n-4111)
    for s in range(n-8276+1):
        for j in range(5):
            k |= 1 << (s+2069*j)
    return k

for n in range(8276,8280):
    m = n-3
    known = seeded(n)
    ps = list(primerange(2,m+1))
    supports = {p:prime_support(n,p) for p in ps}
    small = {p:supports[p] for p in ps if p<3121}
    for p in (2,3,5,7,11,13,17,19):
        # v_p(C(m,i)) by consecutive binomial ratios, with zero valuations at i=0,m.
        v = [0]*(m+1)
        for j in range(p,m+1,p):
            v[j] = v[j//p]+1
        hist = [0]*20
        e = 0
        for i in range(m+1):
            if i:
                e += v[m-i+1]-v[i]
            assert e >= 0
            hist[e] |= 15 << i
        mask = hist[0]
        assert mask == supports[p]
        for j in range(1,20):
            if hist[j]:
                mask |= hist[j]
                small[p**(j+1)] = mask
    # Assess whether secondary congruences can cheaply split any hard join.
    q = [[p for p in ps if 3121<=p<8147 and m//p==a and
          m%p+3<p and (a==1 or p<4111)] for a in (1,2)]
    log = []
    while q[1]:
        width,p = min((((supports[l[-1]] & ~known).bit_count(),-l[-1])
                        for l in q if l))
        p = -p
        q[m//p-1].pop()
        extra = supports[p] & ~known
        if width >= 44:
            candidates = []
            for mod, sup in small.items():
                inside = (sup & extra).bit_count()
                outside = (sup & ~(known|extra)).bit_count()
                if inside and outside<=8:
                    candidates.append((outside,-inside,mod))
            log.append((p,width,sorted(candidates)[:4]))
        known |= extra
    print("row",n,"hard joins (p,width, auxiliary outside/-inside/modulus)",log,flush=True)
```

```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd, prod
from time import monotonic

H = (0, 1, 4, 10, 11, 14, 17, 28, 32, 43, 47, 51, 52)
start = [(0,11,14,17,32,47), (11,14,17,32,47,52)]
P = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)
clock = monotonic()

def insert(B, x):
    while x:
        k = x.bit_length()-1
        if k not in B:
            B[k] = x
            return True
        x ^= B[k]
    return False

def model(S):
    # z = D/(x+S[0]), Y = D^2*y/(x+S[0])^3 gives a monic quintic.
    c = [s-S[0] for s in S[1:]]
    D = prod(c)
    e = [-D//t for t in c]
    g = gcd(*(a-e[0] for a in e))
    h = 1
    for p in P:
        while g % (p*p) == 0:
            h *= p
            g //= p*p
    return tuple((a-e[0])//(h*h) for a in e)

def bad(S):
    return tuple(p for p in P if p == 2 or
                 any((a-b)%p == 0 for a,b in combinations(S,2)))

@lru_cache(maxsize=131072)
def cls(p,n):
    assert n
    if not p:
        return int(n < 0)
    v = 0
    while n % p == 0:
        n //= p
        v ^= 1
    if p == 2:
        u = n % 8
        return v | (int(u in (3,7))<<1) | (int(u in (3,5))<<2)
    return v | (int(pow(n%p,(p-1)//2,p) != 1)<<1)

def hil(p,a,b):
    if not p:
        return a & b
    if p == 2:
        return ((a*(b>>2)) ^ ((a>>2)*b) ^ ((a>>1)*(b>>1))) & 1
    return ((a*(b>>1)) ^ ((a>>1)*b) ^ ((p%4==3)*a*b)) & 1

def pack(t):
    return sum(a<<(3*i) for i,a in enumerate(t))

def local(p,e):
    # Kummer coordinates of W_i - infinity, with the derivative at W_i.
    B = {}
    goal = 2 if not p else 6 if p == 2 else 4
    for i,r in enumerate(e):
        v = [0 if j==i else cls(p,r-s) for j,s in enumerate(e)]
        for j in range(5):
            if j != i:
                v[i] ^= v[j]
        insert(B,pack(v))
    if p and len(B)<goal:
        def vp(n):
            t = 0
            while n%p == 0:
                t += 1
                n //= p
            return t
        depth = max(vp(r-s) for r,s in combinations(e,2))+4
        units = (1,3,5,7) if p==2 else range(1,p)
        power = 1
        for k in range(depth+1):
            # For a fixed offset, identical centers yield identical x.
            for u in units:
                for r in e:
                    x = r+u*power
                    if x in e:
                        continue
                    a,b,c,d,f = v = tuple(cls(p,x-s) for s in e)
                    if a^b^c^d^f == 0:
                        insert(B,pack(v))
                        if len(B) == goal:
                            return tuple(B.values()), goal
            power *= p
    assert len(B)<=goal
    return tuple(B.values()),goal

def screen(S):
    e = model(S)
    ps = bad(S)
    gens = (-1,)+ps
    n = len(gens)
    rows = {}
    defects = []
    for p in (0,)+ps:
        vec,goal = local(p,e)
        if len(vec)<goal:
            defects.append((p,goal-len(vec)))
        gs = [cls(p,g) for g in gens]
        dual = [sum(hil(p,a,b)<<j for j,b in enumerate(gs))
                for a in range(8)]
        for w in vec:
            t = (w>>12)&7
            # Fifth coordinate is the product of the first four, modulo squares.
            row = sum(dual[((w>>(3*i))&7)^t]<<(n*i) for i in range(4))
            insert(rows,row)
        # Local Kummer image is isotropic under the sum of Hilbert pairings.
        assert all(sum(hil(p,(w>>(3*i))&7,(z>>(3*i))&7)
                       for i in range(5))%2==0 for w,z in combinations(vec,2))
    # Missing local generators only weaken these necessary conditions.
    ub = 4*n-len(rows)-4
    assert ub>=0
    return ub,tuple(defects)

todo = sorted(set(combinations(H,6))-set(start),key=lambda S:(len(bad(S)),S))
hist = Counter()
complete = Counter()
low = []
best = 100
for k,S in enumerate(start+todo,1):
    if monotonic()-clock > 250:
        break
    u,defects = screen(S)
    hist[u] += 1
    if not defects:
        complete[u] += 1
    if u<=1:
        low.append((S,u,defects))
    if k<=2 or u<best:
        print("screen",S,"rank_upper",u,"local_deficits",defects,
              "quintic_roots",model(S),flush=True)
    best = min(best,u)
print("screened",sum(hist.values()),"of",len(todo)+2,
      "rank_upper_histogram",sorted(hist.items()),
      "all_local_images_full_histogram",sorted(complete.items()))
print("low_count",len(low),"first_low",low[:32])
```

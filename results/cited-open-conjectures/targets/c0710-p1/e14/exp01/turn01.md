```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
from math import gcd, prod, isqrt
from time import monotonic
from sympy import factorint

M = (0,5,7,12,16,21,25,40,51,52,55,57,62,69)
p0 = 17
sq = {j*j % p0 for j in range(p0)}
ns = (set(range(p0)) - sq) | {0}

def translates(U):
    return tuple(sum(all((b+i) % p0 in S for i in U) for b in range(p0))
                 for S in (sq, ns))

print("M prefix translate counts:", [translates(M[:j]) for j in range(1,len(M)+1)])
sextets = [U for U in combinations(M,6) if len({i % p0 for i in U}) == 6]
print("eligible sextets:", len(sextets), flush=True)
assert len(sextets) == 1289 and translates(M) == (0,0)

@lru_cache(None)
def fac(n):
    return tuple((int(p),int(e)) for p,e in factorint(n).items())

def model(U):
    choices = []
    for h in U:
        ds = [i-h for i in U if i != h]
        c = prod(ds)
        r0 = [-c//d for d in ds]
        k = prod(p**(e//2) for p,e in fac(gcd(*r0)))
        R = tuple(sorted(r//(k*k) for r in r0))
        choices.append((max(map(abs,R)), R, h, c, k))
    _,R,h,c,k = min(choices)
    K = isqrt(prod(-r for r in R))
    assert K*K == prod(-r for r in R) and K*k**5 == c*c
    primes = {2}
    for r,s in combinations(R,2):
        primes.update(p for p,e in fac(s-r))
    return R,h,c,k,K,tuple(sorted(primes))

def insert(B,v):
    while v:
        j = v.bit_length()-1
        if j not in B:
            B[j] = v
            return
        v ^= B[j]

# Split odd-degree 2-descent. The five squareclasses have square product.
# At every good odd prime their valuations are even. Thus four independent
# coordinates can each use the generators -1 and the listed bad primes.
# A global Kummer class is Hilbert-orthogonal to every local Kummer class;
# an incomplete local sample only weakens the resulting upper bound.
def descent(R,primes):
    G = (-1,)+primes
    n = 4*len(G)
    eq = {}
    local_dims, increments = [], []
    tors = [tuple(r-s if s != r else prod(r-t for t in R if t != r)
                  for s in R) for r in R]
    for p in (0,)+primes:  # 0 denotes the real place
        width = 1 if not p else 3 if p == 2 else 2
        mask = (1 << width)-1
        target = 2 if not p else 6 if p == 2 else 4

        @lru_cache(None)
        def sc(a):
            assert a
            if not p:
                return int(a < 0)
            v = 0
            while a % p == 0:
                a //= p
                v ^= 1
            if p == 2:
                return v | ((((a-1)//2)&1)<<1) | ((((a*a-1)//8)&1)<<2)
            return v | (int(pow(a%p,(p-1)//2,p) != 1)<<1)

        def hil(a,b):
            if not p:
                return a&b
            if p == 2:
                return (((a>>1)&(b>>1)) ^ (a&(b>>2)) ^ ((a>>2)&b)) & 1
            return (((p//2)*a*b) ^ (a*(b>>1)) ^ ((a>>1)*b)) & 1

        L = {}
        def add(vals,den=1):
            d = sc(den)
            v = parity = 0
            for j,a in enumerate(vals):
                if not a:
                    return
                z = sc(a)^d
                parity ^= z
                v |= z << (width*j)
            if parity == 0:
                insert(L,v)

        for V in tors:
            add(V)
        add([-r for r in R])  # image of the original positive infinity
        if p and len(L) < target:
            depth = 0
            for a,b in combinations(R,2):
                t,d = b-a,0
                while t % p == 0:
                    t //= p
                    d += 1
                depth = max(depth,d)
            units = (1,3,5,7) if p == 2 else range(1,p)
            for e in range(-2,depth+(5 if p == 2 else 3)):
                if len(L) == target:
                    break
                den,step = p**max(0,-e),p**max(0,e)
                for r in R:
                    if len(L) == target:
                        break
                    for u in units:
                        t = r*den + step*u
                        add([t-den*s for s in R],den)
                        if len(L) == target:
                            break
        assert len(L) <= target, (p,R,len(L))
        before = len(eq)
        gl = [sc(a) for a in G]
        for z in L.values():
            last = (z>>(4*width)) & mask
            row = 0
            for j in range(4):
                b = ((z>>(j*width)) & mask)^last
                for l,a in enumerate(gl):
                    row |= hil(a,b) << (j*len(G)+l)
            insert(eq,row)
        local_dims.append(len(L))
        increments.append(len(eq)-before)
        sc.cache_clear()
    # Full rational 2-torsion has dimension four.
    bound = n-len(eq)-4
    assert bound >= 0
    return bound,n,len(eq),tuple(local_dims),tuple(increments)

jobs = []
for U in sextets:
    R,h,c,k,K,ps = model(U)
    jobs.append((len(ps), translates(U)!=(0,0), max(map(abs,R)),
                 U,R,h,c,k,K,ps))
jobs.sort()
start = monotonic()
hist = Counter()
witnesses = []
for _,_,_,U,R,h,c,k,K,ps in jobs:
    if monotonic()-start > 260:
        break
    ans = descent(R,ps)
    hist[ans[0]] += 1
    if ans[0] <= 1:
        witnesses.append(U)
        if len(witnesses) <= 8:
            print("RANK CANDIDATE", dict(U=U,translates=translates(U),R=R,h=h,
                  c=c,k=k,K=K,places=(0,)+ps,bound=ans[0],ambient=ans[1],
                  constraint_rank=ans[2],local_image_dims=ans[3],
                  constraint_increments=ans[4]), flush=True)
print("tested:",sum(hist.values()),"bound histogram:",sorted(hist.items()),
      "rank candidates:",len(witnesses),flush=True)
```

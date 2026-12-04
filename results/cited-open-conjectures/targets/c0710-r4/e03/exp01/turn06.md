```python
from itertools import combinations
from functools import lru_cache, reduce
from operator import xor
from collections import Counter
from math import gcd, prod

H = (0,1,4,10,11,14,17,28,32,43,47,51,52)
P = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)
seeds = {(0,11,14,17,32,47), (11,14,17,32,47,52), (0,1,4,14,17,32)}

def insert(B,v):
    while v:
        j = v.bit_length()-1
        if j not in B:
            B[j] = v
            return
        v ^= B[j]

@lru_cache(maxsize=131072)
def cls(p,n):
    assert n
    if not p:
        return int(n<0)
    k = 0
    while n%p == 0:
        n //= p
        k ^= 1
    if p == 2:
        return k | ((n%8 in (3,7))<<1) | ((n%8 in (3,5))<<2)
    return k | ((pow(n%p,(p-1)//2,p)!=1)<<1)

def branch(e,i):
    return tuple(e[i]-s if j!=i else prod(e[i]-r for r in e if r!=s)
                 for j,s in enumerate(e))

def pack4(t):
    return sum(a<<(3*i) for i,a in enumerate(t[:4]))

def local(p,e):
    B = {}
    goal = 2 if not p else 6 if p==2 else 4
    for i in range(5):
        insert(B,pack4(tuple(cls(p,a) for a in branch(e,i))))
    if len(B)<goal and p:
        def vp(n):
            v = 0
            while n%p==0:
                n //= p
                v += 1
            return v
        bound = 4+max(vp(s-r) for r,s in combinations(e,2))
        units = (1,3,5,7) if p==2 else range(1,p)
        for k in range(bound+1):
            if len(B)==goal:
                break
            for z in {r+u*p**k for r in e for u in units}-set(e):
                t = tuple(cls(p,z-s) for s in e)
                if reduce(xor,t)==0:
                    insert(B,pack4(t))
                    if len(B)==goal:
                        break
    assert len(B)==goal
    return sorted(B.items(),reverse=True)

def screen(S):
    ds = tuple(s-S[0] for s in S[1:])
    D = prod(ds)
    raw = tuple(-D//d for d in ds)
    g = gcd(*(a-raw[0] for a in raw))
    h2 = 1
    for p in P:
        while g%(p*p)==0:
            h2 *= p*p
            g //= p*p
    e = tuple((a-raw[0])//h2 for a in raw)
    bad = tuple(p for p in P if p==2 or len({s%p for s in S})<6)
    G = (-1,)+bad
    n = len(G)
    rows = {}
    profile = []
    # Independent of the Hilbert-pairing implementation: impose membership
    # directly by reducing each global column modulo the local Kummer span.
    for p in (0,)+bad:
        basis = local(p,e)
        units = [cls(p,a) for a in G]
        constraints = [0]*12
        for i in range(4):
            for j,u in enumerate(units):
                v = u<<(3*i)
                for k,b in basis:
                    if v>>k&1:
                        v ^= b
                while v:
                    bit = v & -v
                    constraints[bit.bit_length()-1] |= 1<<(i*n+j)
                    v -= bit
        for row in constraints:
            insert(rows,row)
        profile.append((p,len(rows)))
    upper = 4*n-len(rows)-4
    assert upper>=0
    if upper!=1:
        return upper,None
    def global_class(a):
        b = int(a<0)
        a = abs(a)
        for j,p in enumerate(bad,1):
            while a%p==0:
                b ^= 1<<j
                a //= p
        assert a==1
        return b
    GB = {}
    for vec in [branch(raw,i) for i in range(4)]+[tuple(-s for s in raw)]:
        v = sum(global_class(a)<<(i*n) for i,a in enumerate(vec[:4]))
        assert all((v&r).bit_count()%2==0 for r in rows.values())
        insert(GB,v)
    if S in seeds:
        print("S",S,"quintic roots",e,"global columns",4*n,
              "cumulative constraint ranks (0=real)",profile,
              "independent global classes",len(GB),flush=True)
    return upper,len(GB)

def primitive_shape(S):
    g = gcd(*(s-S[0] for s in S))
    T = tuple((s-S[0])//g for s in S)
    return min(T,tuple(T[-1]-t for t in reversed(T)))

hist = Counter()
indep = Counter()
flags = 0
shapes = set()
for i,S in enumerate(combinations(H,6)):
    upper,ng = screen(S)
    hist[upper] += 1
    if upper==1:
        flags |= 1<<i
        indep[ng] += 1
        shapes.add(primitive_shape(S))
print("direct-membership upper-bound histogram",sorted(hist.items()))
print("rank-upper-one cases by explicit generator dimension",sorted(indep.items()))
print("distinct primitive shapes up to translation, dilation and reversal",len(shapes))
print("rank-upper-one bitset, bit i = zero-based lexicographic combination i",hex(flags))
```

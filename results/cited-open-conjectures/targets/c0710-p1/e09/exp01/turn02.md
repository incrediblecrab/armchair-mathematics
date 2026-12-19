```python
from itertools import combinations, product
from functools import reduce
from math import gcd, prod
from sympy import factorint, primerange

cases = [
    (0,1,2,51,52,54), (0,1,3,51,52,54), (0,1,2,51,53,54),
    (0,1,3,51,53,54), (0,1,2,52,53,54)
]

def insert(B, x):
    while x:
        k = x.bit_length()-1
        if k not in B:
            B[k] = x
            return
        x ^= B[k]

def vu(n,p):
    assert n
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v,n

def cl(n,p):
    if p == 0:
        return int(n < 0)
    v,u = vu(n,p)
    if p == 2:
        return (v&1) | {1:0,3:6,5:4,7:2}[u%8]
    return (v&1) | (2*int(pow(u%p,(p-1)//2,p) != 1))

def hilb(a,b,p):
    if p == 0:
        return a & b
    v,w = a&1,b&1
    s,t = (a>>1)&1,(b>>1)&1
    if p == 2:
        return (s*t + v*(b>>2) + w*(a>>2))&1
    return (v*t+w*s+v*w*((p-1)//2))&1

def cert(E):
    dif = [abs(a-b) for a,b in combinations(E,2)]
    S = sorted({2} | {int(p) for d in dif for p in factorint(d)})
    G = [-1]+S
    constraints = {}
    local_dims = []
    for p in [0]+S:
        w = 1 if not p else 3 if p==2 else 2
        full = 1 if not p else 3 if p==2 else 2
        B = {}
        def add(vals):
            assert reduce(int.__xor__,vals) == 0
            insert(B,sum(v<<(i*w) for i,v in enumerate(vals)))
        for r in E:
            add([cl(r-e if e!=r else prod(r-a for a in E if a!=r),p) for e in E])
        if p and len(B)<full:
            units = [u for u in range(1,65 if p==2 else 2*p+1) if u%p]
            H = max(vu(d,p)[0] for d in dif)
            for r,h in product(E,range(-3,H+6)):
                den,m = p**max(0,-h),p**max(0,h)
                for u in units:
                    t = [(r-e)*den+u*m for e in E]
                    if not all(t):
                        continue
                    v = [cl(z,p)^cl(den,p) for z in t]
                    if reduce(int.__xor__,v)==0:
                        add(v)
                    if len(B)==full:
                        break
                if len(B)==full:
                    break
        assert len(B)==full, (E,p,len(B),full)
        local_dims.append(len(B))
        for z in B.values():
            v = [(z>>(i*w))&((1<<w)-1) for i in range(3)]
            row = sum(hilb(cl(g,p),v[i]^v[2],p)<<(i*len(G)+j)
                      for i in range(2) for j,g in enumerate(G))
            insert(constraints,row)
    counts = []
    torsbound = 0
    for p in primerange(5,140):
        if p in S:
            continue
        count = p+1
        for x in range(p):
            z = prod(x-e for e in E)%p
            if z:
                count += 1 if pow(z,(p-1)//2,p)==1 else -1
        if gcd(torsbound,count)!=torsbound:
            counts.append((p,count))
            torsbound = gcd(torsbound,count)
    n = 2*len(G)
    return (n,len(constraints),n-len(constraints)-2,torsbound,counts)

def matchings(ds):
    if not ds:
        yield ()
        return
    a = ds[0]
    for i,b in enumerate(ds[1:],1):
        for rest in matchings(ds[1:i]+ds[i+1:]):
            yield ((a,b),)+rest

cache = {}
for I in cases:
    print("\nI =", I)
    for a,b,c,d in combinations(I,4):
        if a+d != b+c:
            continue
        g = gcd(b-a,c-a)
        u,v = (b-a)//g,(c-a)//g
        E = (0,-u*u,-v*v)
        if E not in cache:
            cache[E] = cert(E)
        ans = cache[E]
        print(" symmetric quartet",(a,b,c,d),"gaps",(u,v),
              "(variables, constraints, rankUB, torsionBound, good counts)",ans)
        if ans[2]==0 and ans[3]==8:
            print("  EXCLUDED: the 8 trivial points exhaust the quartet by Lemma 7.")
    for pairs in matchings(I):
        (s,t),(u,v),(w,z) = [(a+b,a*b) for a,b in pairs]
        if (s-u)*(t-z) != (s-w)*(t-v):
            continue
        print(" rational branch involution pairs:",pairs)
        if s==u==w:
            assert s%2==0
            D = tuple((s//2-a)**2 for a,b in pairs)
            M = -prod(D)
            for label,E in [("first",D),("second",tuple(M//d for d in D))]:
                print("  genus-two elliptic quotient",label,"roots",E,"certificate",cert(E))
```

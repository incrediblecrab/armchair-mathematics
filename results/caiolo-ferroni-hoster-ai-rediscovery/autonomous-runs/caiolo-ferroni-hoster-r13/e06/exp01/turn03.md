```python
from itertools import product
from math import comb, factorial, gcd
from functools import reduce, lru_cache
from collections import Counter

def primitive(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    d = reduce(gcd, p, 0)
    return tuple(c//d for c in p)

@lru_cache(None)
def sturm(p):
    assert p[0] and p[-1]
    a = primitive(p)
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a]
    while b:
        seq.append(b)
        div = b if b[-1] > 0 else tuple(-c for c in b)
        rem = a
        while len(rem) >= len(div):
            k = len(rem)-len(div)
            h = gcd(rem[-1],div[-1])
            m,n = div[-1]//h,rem[-1]//h
            rem = primitive([m*v - (n*div[j-k] if j>=k else 0)
                             for j,v in enumerate(rem)])
        a,b = b,tuple(-v for v in rem)
    def V(s):
        s = [v>0 for v in s if v]
        return sum(i!=j for i,j in zip(s,s[1:]))
    return len(p)-len(seq[-1]),V([f[-1]*(-1)**(len(f)-1) for f in seq]),V([f[0] for f in seq])

def gamma_sweep(q):
    B = []
    for e in (1,2,4):
        Q = q**e
        t = [[1]]
        for n in range(1,9):
            old = t[-1]
            t.append([1]+[old[k-1]+Q**k*old[k] for k in range(1,n)]+[1])
        B.append(t)
    L = [tuple((-1)**i*comb(d-i,i) for i in range(d//2+1)) for d in range(19)]
    def combine(rows,n,offset):
        ans = [0]*((n-offset)//2+1)
        for k in range(n):
            d = n-k
            for j,b in enumerate(L[d-offset]):
                b = b if d%2 else -b
                for i,c in enumerate(rows[k]):
                    ans[i+j] += b*c
        return tuple(ans)
    F = {(0,0,0):(1,)}
    for a,b,c in product(range(9),repeat=3):
        v = (a,b,c)
        n = a+b+c
        target = min(v)>=3 and len(set(v))==3
        if n==0 or (n>=18 and not target):
            continue
        rows = [[0]*(k//2+1) for k in range(min(n,18))]
        for i,bi in enumerate(B[0][a]):
            for j,bj in enumerate(B[1][b]):
                t = bi*bj
                for k,bk in enumerate(B[2][c]):
                    s = i+j+k
                    if s>=len(rows):
                        break
                    m = t*bk
                    for h,x in enumerate(F[i,j,k]):
                        rows[s][h] += m*x
        if n<18:
            F[v] = combine(rows,n,0)
        if target:
            for r in range(9,min(n,18)+1):
                yield v,r,combine(rows,r,1)

BITS = 128
BASE = 1<<BITS
# Each flag polynomial has nonnegative coefficients of sum <= 24!:
# at q=1 it counts Boolean flags. Flag inclusion-exclusion and the
# stable-set gamma sum give this l1 bound even for signed coefficients.
BOUND = 4**17 * factorial(24)
assert 2*BOUND < BASE
def leading(x):
    assert x>0
    d = ((2*x).bit_length()-1)//BITS
    place = 1 << (d*BITS)
    c = (x+place//2)//place
    assert 0<c<=BOUND and abs(x-c*place)*BASE<=BOUND*place
    return d,c

def edges(deg,lc):
    hull = []
    for j in range(len(deg)):
        while len(hull)>=2:
            a,b = hull[-2:]
            if (deg[b]-deg[a])*(j-b) > (deg[j]-deg[b])*(b-a):
                break
            hull.pop()
        hull.append(j)
    for a,b in zip(hull,hull[1:]):
        p = primitive([lc[j] if (deg[j]-deg[a])*(b-a)==(deg[b]-deg[a])*(j-a)
                       else 0 for j in range(a,b+1)])
        yield a,b,p

for q in (3,4,8):
    counts = Counter()
    for v,r,g in gamma_sweep(q):
        sd,vm,v0 = sturm(primitive(g))
        counts["cases"] += 1
        counts["full simple negative"] += (min(g)>0 and sd==vm-v0==len(g)-1)
        if vm-v0<sd:
            print("FINITE CANDIDATE",v,r,q,g,(sd,vm,v0),flush=True)
            break
    print("q",q,dict(counts),flush=True)
    sturm.cache_clear()

counts, edgecounts, patterns = Counter(),Counter(),Counter()
flags = []
for v,r,g in gamma_sweep(BASE):
    deg,lc = zip(*(leading(x) for x in g))
    strict = any(2*deg[j]<deg[j-1]+deg[j+1] for j in range(1,len(g)-1))
    counts["cases"]+=1
    counts["strict degree violations"]+=strict
    ed = list(edges(deg,lc))
    patterns[tuple(b-a for a,b,_ in ed)]+=1
    for a,b,p in ed:
        sd,vm,v0 = sturm(p)
        edgecounts[b-a,sd,vm-v0]+=1
        if strict or vm-v0<sd or sd<b-a:
            if len(flags)<12:
                flags.append((v,r,deg,lc,a,b,p,(sd,vm,v0)))
    if (v,r) in (((3,4,5),9),((6,7,8),18),((8,7,6),18)):
        print("hull",v,r,"degrees",deg,"LC",lc,"edges",ed,flush=True)
print("symbolic",dict(counts),"edge (length,square-free degree,negative roots):",sorted(edgecounts.items()))
print("edge length patterns",patterns.most_common(15))
print("first flags",flags,flush=True)
```

```python
from itertools import combinations, product
from collections import Counter
from math import gcd, prod
from time import monotonic

start = monotonic()
E = tuple(range(8))
H = {15, 51, 195, 60, 204}
def mask(I):
    return sum(1 << i for i in I)

# Compute the RHS independently, using Mobius functions of flat intervals.
def rank(x):
    return 3 if x in H else min(4, x.bit_count())

flats = [x for x in range(256) if all(rank(x | (1 << i)) > rank(x)
         for i in E if not (x >> i & 1))]
def beta(lo, hi):
    mu = {}
    for z in flats:
        if z & lo == lo and z & hi == z:
            mu[z] = 1 if z == lo else -sum(v for y,v in mu.items() if y & z == y)
    s = rank(hi) - rank(lo)
    return (-1)**(s-1) * sum(v*(rank(hi)-rank(z)) for z,v in mu.items())

W = (1,7,2,3,11,13,5,1)  # actual last weight is s=t/30
rhs = Counter()
weights = {}
for x in flats:
    if x in (0,255):
        continue
    w = beta(0,x)*beta(x,255)
    if w:
        weights[x] = w
        y = 255^x if x & 1 else x
        rhs[(bool(y & 128),prod(W[i] for i in E if y >> i & 1))] += w if x & 1 else -w
print("beta(M), nonzero flat weights (bitmask:weight):",beta(0,255),weights,flush=True)

D,U = Counter(),Counter()
for i in range(1,8):
    k = (i==7,W[i])
    D[k] = 19 if i in (1,2,3) else 20
    U[k] = 12
for c in [D,U]:
    c[False,858] = c[True,30] = 1
U[True,30030], U[True,715] = 7,1
ratio = U.copy()
ratio.subtract(D)
assert ratio == rhs
print("noncancelled RHS factors ((depends on s, multiplier), exponent):",
      sorted((k,v) for k,v in rhs.items() if v),flush=True)

reps = [int(x,16) for x in """
f8200f8200000 f8200fc200000 f8200fc300000 f8200fd200000 f8200fd300000 f8200fd340000
f8200fe300000 f8200fe380000 f8200ff200000 f8200ff300000 f8200ff340000 f8200ff380000
f8200ff3c0000 f8200ffa00000 f8200ffb00000 f8200ffb40000 f8200ffb80000 f8200ffbc0000
f8200ffbe0000 fc200fc300000 fc200fd300000 fc200fd340000 fc200fe380000 fc200ff300000
fc200ff340000 fc200ff380000 fc200ff3c0000 fc200ffb00000 fc200ffb40000 fc200ffb80000
fc200ffbc0000 fc300fc300000 fc300fd300000 fc300fd340000 fc300fe380000 fc300ff300000
fc300ff340000 fc300ff380000 fc300ff3c0000 fc300ffb00000 fc300ffb40000 fc300ffb80000
fd200fd340000 fd200ff340000 fd200ff380000 fd200ffb40000 fd200ffb80000 fd300fd340000
fd300ff340000 fd300ff380000 fd340fd340000 fe200ff340000 fe200ffb40000 fe300ff340000
""".split()]
idx = {b:k for k,b in enumerate(b for b in combinations(E,4) if mask(b) not in H)}
def topes(h):
    rays = set()
    for I in combinations(E,3):
        m = n = 0
        for e in E:
            if e in I:
                continue
            k = idx.get(tuple(sorted(I+(e,))))
            if k is not None:
                m |= 1<<e
                if ((h>>k) + sum(i>e for i in I)) & 1:
                    n |= 1<<e
        rays.update([(m,n),(m,m^n)])
    ans = []
    for a in range(256):
        cover = inf = 0
        for m,n in rays:
            if a & m == n:
                cover |= m
                inf |= 255^m
        if cover == 255:
            ans.append((a,inf))
    return ans
perms = []
for ab,cd in product(range(2),repeat=2):
    dest = (ab,1-ab,2+cd,3-cd)
    for sw in product(range(2),repeat=4):
        pi = tuple(2*dest[e//2]+((e%2)^sw[e//2]) for e in E)
        tr = [mask(pi[i] for i in E if a>>i&1) for a in range(256)]
        perms.append((pi,pi.index(0),tr))
def canonical(S):
    return min(tuple(sorted(x^u for x in S)) for u in S)
fulls, minors = {},{}
for h in reps:
    T = topes(h)
    for pi,g,tr in perms:
        F = [(tr[a]>>1,bool(z>>g&1)) for a,z in T if not a>>g&1]
        fulls.setdefault(canonical([a for a,_ in F]),(h,pi))
        minors.setdefault(canonical([a for a,u in F if u]),(h,pi))
print("distinct full and unbounded matrices up to sign translation:",
      len(fulls),len(minors),flush=True)

K = [prod(W[i+1] for i in range(6) if x>>i&1) for x in range(64)]
def det(a):
    prev = sign = 1
    for i in range(len(a)-1):
        if not a[i][i]:
            j = next((j for j in range(i+1,len(a)) if a[j][i]),None)
            if j is None:
                return 0
            a[i],a[j] = a[j],a[i]
            sign = -sign
        top = a[i][i+1:]
        p = a[i][i]
        for r in a[i+1:]:
            b = r[i]
            r[i+1:] = [(p*x-b*y)//prev for x,y in zip(r[i+1:],top)]
        prev = p
    return sign*a[-1][-1] if a else 1

def certify(S, expected):
    low = {x for x in S if x<64}
    high = {x-64 for x in S if x>=64}
    P = sorted(low & high)
    L,R = sorted(low-high),sorted(high-low)
    order = P+L+R
    a = [[K[i^j] for j in order] for i in order]
    q,l = len(P),len(L)
    # Both s-layers contain P. Their joint principal determinant is
    # det(K_PP)^2 (1-s^2)^q. Their Schur complement conditions the
    # six-bit kernel on P and multiplies just its L,R blocks by s.
    d = 1
    for i in range(q):
        if not a[i][i]:
            j = next(j for j in range(i+1,q) if a[j][i])
            a[i],a[j] = a[j],a[i]
        p = a[i][i]
        top = a[i][i+1:]
        for r in a[i+1:]:
            b = r[i]
            r[i+1:] = [(p*x-b*y)//d for x,y in zip(r[i+1:],top)]
        d = p
    Z = [r[q:] for r in a[q:]]
    g = gcd(*(x for r in Z for x in r))
    Z = [[x//g for x in r] for r in Z]
    k = len(Z)
    def residual(s):
        return det([[v if (i<l)==(j<l) else s*v for j,v in enumerate(r)]
                    for i,r in enumerate(Z)])
    v0 = residual(0)
    const = prod((1-b*b)**e for (active,b),e in expected.items() if not active)
    if d*d*g**k*v0 != const*d**k:
        return ("constant mismatch",),None
    factors = {b:e for (active,b),e in expected.items() if active}
    factors[1] -= q
    assert factors[1]>=0
    # Residual is even in s, of degree in s^2 at most rank(Z_LR):
    # each nonzero minor of the off-diagonal perturbation has size
    # at most twice that rank. Recognize ranks zero and one exactly.
    C = [r[l:] for r in Z[:l]]
    bound = min(l,k-l)
    nz = next(((i,j) for i,r in enumerate(C) for j,v in enumerate(r) if v),None)
    if nz is None:
        bound = 0
    else:
        i,j = nz
        if all(r[b]*C[i][j]==r[j]*C[i][b] for r in C for b in range(k-l)):
            bound = 1
    m = max(bound,sum(factors.values()))
    for s in range(1,m+1):
        actual = residual(s)
        target = v0*prod((1-(b*s)**2)**e for b,e in factors.items())
        if actual != target:
            return ("residual mismatch",s,actual,target),None
    return None,(q,m)

for name,sets,expected in [("unbounded",minors,U),("full",fulls,D)]:
    hist = Counter()
    for S,(h,pi) in sets.items():
        err,stats = certify(S,expected)
        if err:
            print("FAIL",name,hex(h),pi,err,flush=True)
            break
        hist[stats] += 1
    else:
        print("EXACT Q[s] PASS:",name,len(sets),
              "(common projections, residual interpolation degree):",dict(hist),
              "elapsed",round(monotonic()-start,2),flush=True)
```

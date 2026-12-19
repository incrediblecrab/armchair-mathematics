```python
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import isqrt
from collections import Counter

# Resolve the two classes for which the previous sweep certified only ">10".
@cache
def sites(d):
    return tuple(i for i in range(1,d) if abs(2*i-d)<=8)

@cache
def layouts(d,s):
    return tuple((u,j,v,l) for u,v in combinations(sites(d),2)
                 for j,l in product(range(1,4),repeat=2)
                 if j!=l and j+l==s and (u,j,v,l)<=(d-v,l,d-u,j))

def above(d,k,t,m,b):
    S = 1<<b
    Q = S*S
    assert m>0 and (not t or m>=2*S)
    hub = (m*m-k*Q,m)
    special = {0:hub,d:hub}
    for u,j in zip(t[::2],t[1::2]):
        a,c = 1,m
        for _ in range(j):
            a,c = c,m*c-Q*a
        special[u] = (c,a)
    a,c,old,sign,neg = 0,1,1,1,0
    for i in range(d+1):
        A,B = special.get(i,(m,1))
        a,c,old = c,A*c-((old*B*a)<<(2*b)),B
        if c:
            sgn = 1 if c>0 else -1
            neg += sign!=sgn
            sign = sgn
    return neg

def gap(d,k,t=()):
    D = (k-1)**(d-1)
    b = (D.bit_length()+1)//2+65
    S = 1<<b
    c = isqrt(k*k*S*S//(k-1))
    w = isqrt(S*S//D)+2
    floor = 2*S if t else 1
    @cache
    def N(m):
        return above(d,k,t,m,b)
    while True:
        lo,hi = max(floor,c-w),c+w+1
        if N(lo)>=2 and N(hi)==0:
            break
        assert lo>floor or N(lo)>=2
        w *= 2
    def root(rank):
        a,z = lo,hi
        while z-a>1:
            m = (a+z)//2
            if N(m)>=rank:
                a = m
            else:
                z = m
        return a
    v = root(1)-root(2)
    return F(v-1,S),F(v+1,S)

@cache
def best(n):
    K = range(3,(n-2)//2+1)
    h = max(K,key=lambda k:(k-1)**(n-2*k-2))
    bounds = {h:gap(n-2*h-1,h)}
    U = bounds[h][1]
    assert U*n*n<1
    b = U.denominator.bit_length()+2
    S = 1<<b
    w = int(U*S/2)+1
    for k in K:
        if k==h:
            continue
        d = n-2*k-1
        c = isqrt(k*k*S*S//(k-1))
        if above(d,k,(),c-w,b)==above(d,k,(),c+w,b)==1:
            continue
        bounds[k] = gap(d,k)
    h = min(bounds,key=lambda a:bounds[a][1])
    assert all(bounds[h][1]<v[0] for a,v in bounds.items() if a!=h)
    return h,bounds[h]

@cache
def lower(d,k):
    Q = 1024
    active = set(sites(d))
    def positive(m):
        z,p = Q*Q,m*m
        hub = (p-k*z,m)
        arm = (p*p-3*p*z+z*z,m*(p-2*z))
        a,c,old = 0,1,1
        for i in range(d+1):
            A,B = hub if i in (0,d) else arm if i in active else (m,1)
            a,c,old = c,A*c-z*old*B*a,B
            if c<=0:
                return False
        return True
    m = isqrt(k*k*Q*Q//(k-1))
    lo,hi = m,m+1
    while not positive(hi):
        hi = m+2*(hi-m)
    while hi-lo>1:
        v = (lo+hi)//2
        if positive(v):
            hi = v
        else:
            lo = v
    delta = F(m-isqrt(5*Q*Q)-1,Q)
    assert delta>0
    a,c = 0,1
    for _ in range(d-1):
        a,c = c,hi*c-Q*Q*a
    return 2/(F(c,Q**(d-1))*(1+F(k*Q*Q,m*m)+1/delta**2)+2/delta)

def witness(d,k,t,M,target):
    # A pair of points with inertia one proves the gap exceeds target/sqrt(M).
    b = (M.bit_length()+1)//2+12
    S = 1<<b
    w = isqrt(target*target*S*S//M)+1
    w0 = isqrt(S*S//((k-1)**(d-1)))+2
    c = isqrt(k*k*S*S//(k-1))
    @cache
    def N(x):
        return above(d,k,t,x,b)
    def fits(x):
        return N(x+w)==1 or (x-w>=2*S and N(x-w)==1)
    if N(c)==1 and fits(c):
        return True
    lo = max(2*S,c-w0)
    step = max(w,w0)
    hi = c+step
    while N(hi):
        if N(hi)==1 and fits(hi):
            return True
        step *= 2
        hi = c+step
    while hi-lo>max(1,w//128):
        m = (lo+hi)//2
        if N(m)>=2:
            lo = m
        else:
            hi = m
            if N(m)==1 and fits(m):
                return True
    return N(hi)==1 and N(hi+w)==1

# Seed a separate integer cutoff for reflected sites and nonreflected sites.
cuts = [100,100]
for n,k in product((35,36,37),(6,7)):
    d = n-2*k-4
    _,J = best(n)
    for t in layouts(d,3):
        cat = int(t[0]+t[2]!=d)
        upper = gap(d,k,t)[1]/J[0]
        cuts[cat] = min(cuts[cat],upper.__ceil__())
assert max(cuts)<100  # k<=3 was certified above 100 in turn 4
print("cutoffs: length stagger only, both staggers",cuts,flush=True)

rows = [[],[]]
counts = Counter()
for n in range(35,200):
    M = max((h-1)**(n-2*h-2) for h in range(3,(n-2)//2+1))
    for s in (3,4,5):
        for k in range(4,(n-s-4)//2+1):
            d = n-2*k-s-1
            cases = layouts(d,s)
            if not cases:
                continue
            sq = M*lower(d,k)**2
            if sq>max(cuts)**2:
                counts["group bound"] += len(cases)
                continue
            for t in cases:
                cat = int(t[0]+t[2]!=d)
                if sq>cuts[cat]**2:
                    counts["group bound"] += 1
                elif witness(d,k,t,M,cuts[cat]):
                    counts["inertia witness"] += 1
                else:
                    counts["two-root isolation"] += 1
                    h,J = best(n)
                    I = gap(d,k,t)
                    L,U = I[0]/J[1],I[1]/J[0]
                    if L<=cuts[cat]:
                        rows[cat].append((L,U,(n,k,d,t,h),I))
print("method counts (k>=4, unequal arms)",dict(counts))
for name,rr,cut in zip(("length stagger only","both staggers"),rows,cuts):
    rr.sort(key=lambda row:row[1])
    L,U,obj,I = rr[0]
    assert U<cut and all(U<a for a,_,_,_ in rr[1:])
    print(name,"unique minimum (n,k,d,(u,j,v,l),winning k)",obj,
          "ratio times 10^9:",(L*10**9).__floor__(),(U*10**9).__ceil__(),
          "2^72 gap:",(I[0]*2**72).__floor__(),(I[1]*2**72).__ceil__(),
          flush=True)
```

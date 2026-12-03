```python
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import isqrt
from collections import Counter

@cache
def sites(d):
    return tuple(i for i in range(1,d) if abs(2*i-d) <= 8)

@cache
def layouts(d,s):
    return tuple((u,j,v,l) for u,v in combinations(sites(d),2)
                 for j,l in product(range(1,4),repeat=2)
                 if j+l == s and (u,j,v,l) <= (d-v,l,d-u,j))

# Exact inertia after eliminating the hub leaves and pendant paths.
def count(d,k,layout,m,b):
    Q = 1 << (2*b)
    assert m > 0 and (not layout or m >= 2 << b)
    hub = (m*m-k*Q,m)
    site = {0:hub,d:hub}
    for u,j in zip(layout[::2],layout[1::2]):
        a,c = 1,m
        for _ in range(j):
            a,c = c,m*c-Q*a
        site[u] = (c,a)
    prev,cur,old,sign,neg = 0,1,1,1,0
    for i in range(d+1):
        A,B = site.get(i,(m,1))
        nxt = A*cur-((B*old*prev) << (2*b))
        if nxt:
            sgn = 1 if nxt>0 else -1
            neg += sgn != sign
            sign = sgn
        prev,cur,old = cur,nxt,B
    return neg

def gap(d,k,layout=(),extra=25):
    D = (k-1)**(d-1)
    b = (D.bit_length()+1)//2+extra
    S = 1 << b
    c = isqrt(k*k*S*S//(k-1))
    w = isqrt(S*S//D)+2
    floor = 2*S if layout else 1
    @cache
    def N(x):
        return count(d,k,layout,x,b)
    while True:
        lo,hi = max(floor,c-w),c+w+1
        if N(lo)>=2 and N(hi)==0:
            break
        assert lo>floor or N(lo)>=2
        w *= 2
    def root(rank):
        a,z = lo,hi
        while z-a>1:
            t = (a+z)//2
            if N(t)>=rank:
                a = t
            else:
                z = t
        return a
    x,y = root(1),root(2)
    return F(x-y-1,S),F(x-y+1,S)

@cache
def best(n):
    K = range(3,(n-2)//2+1)
    h = max(K,key=lambda k:(k-1)**(n-2*k-2))
    bounds = {h:gap(n-2*h-1,h,extra=72)}
    U = bounds[h][1]
    assert U*n*n < 1  # k=0,1,2 lose by the path/double-fork formulas.
    b = U.denominator.bit_length()+2
    S = 1 << b
    w = int(U*S/2)+1
    for k in K:
        if k==h:
            continue
        d = n-2*k-1
        c = isqrt(k*k*S*S//(k-1))
        if count(d,k,(),c-w,b)==count(d,k,(),c+w,b)==1:
            continue
        bounds[k] = gap(d,k,extra=72)
    h = min(bounds,key=lambda k:bounds[k][1])
    assert all(bounds[h][1]<v[0] for k,v in bounds.items() if k!=h)
    return h,bounds[h]

# Reconstruct the threshold-10 screening groups from turn 2.
Q = 1024
sqrt5hi = isqrt(5*Q*Q)+1
@cache
def lower(d,k):
    active = set(sites(d))
    def positive(m):
        q = Q*Q
        t = m*m
        hub = (t-k*q,m)
        arm = (t*t-3*t*q+q*q,m*(t-2*q))
        a,c,last = 0,1,1
        for i in range(d+1):
            A,B = hub if i in (0,d) else arm if i in active else (m,1)
            a,c,last = c,A*c-q*last*B*a,B
            if c<=0:
                return False
        return True
    m = isqrt(k*k*Q*Q//(k-1))
    lo,hi = m,m+1
    while not positive(hi):
        hi = m+2*(hi-m)
    while hi-lo>1:
        t = (lo+hi)//2
        if positive(t):
            hi = t
        else:
            lo = t
    delta = F(m-sqrt5hi,Q)
    a,c = 0,1
    for _ in range(d-1):
        a,c = c,hi*c-Q*Q*a
    return 2/(F(c,Q**(d-1))*(1+F(k*Q*Q,m*m)+1/delta**2)+2/delta)

groups = {}
for n in range(35,200):
    M = max((h-1)**(n-2*h-2) for h in range(3,(n-2)//2+1))
    for s in range(2,7):
        for k in range(4,(n-s-4)//2+1):
            d = n-2*k-s-1
            if layouts(d,s) and M*lower(d,k)**2 <= 100:
                groups[n,k,d,s] = layouts(d,s)
print("screen survivors",len(groups),"groups,",
      sum(map(len,groups.values())),"layouts",flush=True)

tables = {a:[] for a in ("all","symmetric","site stagger","length stagger","both staggers")}
thresholds = Counter()
for (n,k,d,s),cases in groups.items():
    h,J = best(n)
    for t in cases:
        I = gap(d,k,t)
        L,U = I[0]/J[1],I[1]/J[0]
        u,j,v,l = t
        cat = ("symmetric" if j==l else "length stagger") if u+v==d else (
              "site stagger" if j==l else "both staggers")
        row = (L,U,(n,k,d,t,h))
        tables["all"].append(row)
        tables[cat].append(row)
        for q in (1,6,7,8,9,10):
            assert not L <= q <= U, (row,q)
            thresholds[q] += U<q
print("exact counts below each threshold, including screened layouts:",dict(thresholds))
for cat,rows in tables.items():
    if not rows:
        print(cat,"all ratios > 10")
        continue
    L,U,obj = min(rows,key=lambda a:a[1])
    if L>10:
        print(cat,"all ratios > 10")
        continue
    ties = [o for a,b,o in rows if a<=U]
    n,k,d,t,h = obj
    I,J = gap(d,k,t,extra=80),best(n)[1]
    L,U = I[0]/J[1],I[1]/J[0]
    print(cat,"minimum: (n,k,d,(u,j,v,l),winning comet k)",obj,
          "ratio times 10^9 enclosed by",L.__mul__(10**9).__floor__(),
          U.__mul__(10**9).__ceil__(),"possible minimizers",ties,
          "2^72 gap enclosure",(int(I[0]*2**72),-(-I[1]*2**72).__floor__()),flush=True)
```

```python
from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache, reduce
from math import gcd, lcm
from collections import Counter

orders = (1, 2, 3, 4, 6, 12)
phi = {1:1, 2:1, 3:2, 4:2, 6:2, 12:4}
D = {1:(1,-1), 2:(1,1), 3:(1,1,1), 4:(1,0,1),
     6:(1,-1,1), 12:(1,0,-1,0,1)}

def mul(a,b):
    v = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j] += x*y
    return tuple(v)

@lru_cache(None)
def det(w):
    return reduce(mul,(D[i] for i in w),(1,))

@lru_cache(None)
def power_type(w,p):
    z = []
    for i in w:
        j = i//gcd(i,p)
        z += [j]*(phi[i]//phi[j])
    return tuple(sorted(z))

def coeff(a,i):
    return a[i] if 0 <= i < len(a) else 0

def types(n,start=0):
    if n == 0:
        yield ()
    for i in range(start,len(orders)):
        j = orders[i]
        if phi[j] <= n:
            for tail in types(n-phi[j],i):
                yield (j,)+tail

def raysets(w,cap):
    allowed = [s for s in orders if s > 1 and
               lcm(*(i for i in w if s%i==0)) == s]
    def rec(j,r,ls):
        if j == len(allowed):
            if sum(ls)>=9 and all(sum(s%i==0 for s in ls)>=w.count(i) for i in set(w)):
                yield tuple(ls)
            return
        s = allowed[j]
        for a in range(r//s+1):
            yield from rec(j+1,r-a*s,ls+[s]*a)
    yield from rec(0,cap,[])

# Lower bound from the fixed-slice fan. A generic half-open decomposition
# has h_j maximal cones with j open walls; h_0=h_p=1 and every h_j>=1.
# No bound is asserted when an intermediate minimum is negative.
@lru_cache(None)
def slice_bound(v,cycles,k):
    p = v.count(1)
    if p == 0:
        return coeff(det(v),k)
    wd = Counter(v)
    avail = dict(cycles)
    mins = [None]*(p+1)
    for ls in combinations_with_replacement(avail,p):
        used = Counter(ls)
        if any(used[s]>avail[s] for s in used):
            continue
        consumed = Counter(i for s in ls for i in orders if s%i==0)
        if any(consumed[i]>wd[i] for i in consumed):
            continue
        d = det(tuple(sorted((wd-consumed).elements())))
        for j in range(p+1):
            val = min(coeff(d,k-sum(sub)) for sub in combinations(ls,j))
            if mins[j] is None or val<mins[j]:
                mins[j]=val
    if mins[0] is None:
        return "no carrier"
    if any(v<0 for v in mins[1:-1]):
        return None
    return sum(mins)

def cycles(ls,p):
    ct = Counter()
    for s in ls:
        a = gcd(s,p)
        ct[s//a] += a
    return tuple(sorted(ct.items()))

# All effective rational graded characters with no trivial summand and
# the specified generator trace, subject to the supplied pooling bound.
@lru_cache(None)
def profiles(c):
    inds = orders[1:]
    char = {r:tuple(-det(power_type((r,),12//o))[1] for o in orders) for r in inds}
    ans = []
    cap = -4*c
    for a in range(cap+1):
        for b in range((cap-a)//2+1):
            e = c+a+b
            if e<0:
                continue
            rem = cap-a-2*b-2*e
            for d in range(rem//2+1):
                for f in range((rem-2*d)//4+1):
                    mult=(a,b,d,e,f)
                    h=tuple(sum(n*char[r][j] for n,r in zip(mult,inds)) for j in range(6))
                    assert h[-1]==c
                    if h[1]+2*h[4]>=0 and min(h[i] for i in (1,2,3))>=0:
                        ans.append(h)
    return tuple(ans)

ws=list(types(8))
print("8D types by (faithful, generator fixes a direction):",
      sorted(Counter((lcm(*w)==12,1 in w) for w in ws).items()))
print("faithful fixed-line types containing a six-cycle module:",
      [w for w in ws if lcm(*w)==12 and w.count(1)==1 and {1,2,3,6}<=set(w)])
survivors=[]
for k in (3,4):
    print("GRADE",k,"  W : generator trace, ray multisets, multisets after slice/character test")
    for w in ws:
        if 1 in w or lcm(*w)!=12:
            continue
        c=det(w)[k]
        if c>=0:
            continue
        raw=left=0
        for ls in raysets(w,8-4*c):
            raw+=1
            bounds=[]
            for o in orders[1:-1]:
                p=12//o
                v=power_type(w,p)
                bd=slice_bound(v,cycles(ls,p),k)
                bounds.append((bd,1 not in v))
            if any(b=="no carrier" for b,_ in bounds):
                continue
            feasible=[h for h in profiles(c) if h[0]>=sum(ls)-8 and
                      all(b is None or (h[j]==b if exact else h[j]>=b)
                          for j,(b,exact) in enumerate(bounds,1))]
            if feasible:
                left+=1
                survivors.append((k,w,ls,len(feasible),feasible[0],bounds))
        print(w,":",c,raw,left)
print("remaining counts by (grade,type):",Counter((k,w) for k,w,*_ in survivors))
for row in survivors[:40]:
    print("survivor",row)
```

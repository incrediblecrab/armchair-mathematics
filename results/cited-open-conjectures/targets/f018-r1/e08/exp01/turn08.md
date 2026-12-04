```python
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb
from time import monotonic

# Eliminate F as well as r. After a term a^I c^k u^L s^S t^H of
# W0=(15 numerator)^A(57 numerator)^D(17 numerator)^E, let x count ut's
# in P^r. The seven residual counts in 18^F and P^r are
# i-I, m-S, r-l+L, x, l-L-x, h-H-m+S-x, F-i+I-h+H+x.
# The summand of K/r! is F! divided by their seven factorials.
words = (("", "a", "u", "au", "ut"), ("", "c", "s", "su"),
         ("", "a", "t", "c", "ca", "ct", "st"), ("", "a", "t", "st"),
         ("", "u", "ut"))
steps = [tuple(tuple(w.count(v) for v in "acust") for w in ws) for ws in words]

def expand(pows):
    W = {(0,)*5:1}
    for st,n in zip(steps,pows):
        for _ in range(n):
            V = defaultdict(int)
            for pt,val in W.items():
                for d in st:
                    V[tuple(x+y for x,y in zip(pt,d))] += val
            W = V
    return W

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def residual(F,r,i,l,m,h):
    return C(F,i)*C(F-i,m)*C(r,l)*C(F-i-m+l,h-m)

W0 = expand((1,2,2))
for F,r in ((0,3),(2,0),(2,3)):
    W = expand((1,2,2,F,r))
    Wcheck = defaultdict(int)
    for (I,k,L,S,H),v in W0.items():
        for i,l,m,h in product(range(F+1),range(r+1),range(F+1),range(F+r+1)):
            w = residual(F,r,i,l,m,h)
            if w:
                Wcheck[I+i,k,L+l,S+m,H+h] += v*w
    assert Wcheck == W
    print("independent seven-count kernel check, F,r,coefficients:",F,r,len(W))

# Within a group fix all four combined W0 loads and the combined x.
# For the last four residuals, a rectangular distance threshold confines
# x_left-x_right (on its parity grid) to four intervals. Having at least
# n grid points in their intersection is equivalent to upper bounds on
# all six pairwise distances between interval centers: shrink each upper
# end by 2(n-1) and test every lower end against every upper end.
# Thus rectangular domination in the nine distances below suffices,
# independently of F,r, the combined x, and every extraction load.
@lru_cache(maxsize=200000)
def point(I,L,S,H,shift):
    centers = (0,-L,-H+S-shift,-I-H-shift)
    return (abs(I)//2,abs(S)//2,abs(L-shift)//2,
            *(abs(a-b)//2 for a,b in combinations(centers,2)))

def dominates_test(bucket,mp,ep):
    bal = {p:mp*u-ep*v for p,(u,v) in bucket.items() if mp*u!=ep*v}
    neg = sorted((p for p in bal if bal[p]<0),key=sum)
    if not neg:
        return True,None,0
    pos = sorted((p for p in bal if bal[p]>0),key=sum,reverse=True)
    # A matched unit certifies *all* rectangles containing its negative point.
    stock = {p:bal[p] for p in pos}
    for q in neg:
        need = -bal[q]
        for p in pos:
            if stock[p] and all(x<=y for x,y in zip(p,q)):
                a = min(need,stock[p])
                stock[p] -= a
                need -= a
                if not need:
                    break
        if need:
            break
    else:
        return True,None,0

    # Exact fallback on the ORIGINAL (uncancelled) masses. A bad rectangle
    # can be shrunk to the coordinatewise maximum of its negative points.
    pts = neg+pos
    negbits = (1<<len(neg))-1
    dims = []
    for j in range(len(pts[0])):
        limits = sorted({q[j] for q in neg})
        dims.append([sum(1<<i for i,p in enumerate(pts) if p[j]<=t) for t in limits])
    masks = {(1<<len(pts))-1}
    for dim in sorted(dims,key=len):
        masks = {s&b for s in masks for b in dim if s&b&negbits}
    vals = [bal[p] for p in pts]
    for mask in masks:
        mass = sum(v for i,v in enumerate(vals) if mask>>i&1)
        if mass<0:
            limit = tuple(max(q[j] for i,q in enumerate(neg) if mask>>i&1)
                          for j in range(len(pts[0])))
            return False,(limit,mass),len(masks)
    return True,None,len(masks)

def check(case,deadline):
    A,D,E = case
    N=D+E
    W = expand(case)
    layer = defaultdict(list)
    for (i,k,l,m,h),v in W.items():
        layer[k].append((i,l,m,h,v))
    groups = boxes = weakbad = strongbad = 0
    first = None
    for k in range(1,N):
        if monotonic()>deadline:
            return None
        data = defaultdict(dict)
        for side,shift,kl,kr in ((1,2,k-1,k+1),(0,0,k,k)):
            for i,l,m,h,v in layer[kl]:
                for I,L,M,H,w in layer[kr]:
                    key = (i+I,l+L,m+M,h+H)
                    if side and key not in data:
                        data[key]={}
                    if not side and key not in data:
                        continue
                    bucket = data[key]
                    p=point(i-I,l-L,m-M,h-H,shift)
                    if p not in bucket:
                        bucket[p]=[0,0]
                    bucket[p][side]+=v*w
        for key,bucket in data.items():
            groups+=1
            ok,ex,nbox = dominates_test(bucket,k*(N-k),(k+1)*(N-k+1))
            boxes+=nbox
            if not ok:
                strongbad+=1
                ok2,ex2,nbox = dominates_test(bucket,1,1)
                boxes+=nbox
                weakbad+=not ok2
                if first is None or (not ok2 and first[-1] is None):
                    first=(k,key,ex,ex2)
        del data
    print("A,D,E",case,"groups,exact fallback masks,strong/ordinary bad groups:",
          groups,boxes,strongbad,weakbad,"first:",first,flush=True)
    return groups,strongbad,weakbad

start=monotonic()
cases=[(1,1,1),(1,2,1),(1,1,2),(2,1,1),(1,2,2),(2,2,1),(2,1,2),
       (1,3,2),(2,2,2),(2,1,3),(1,2,3),(0,4,3),(3,2,1),(2,3,2),
       (1,3,3),(3,1,3),(1,4,3),(2,2,3)]
cert=[]
for case in cases:
    if monotonic()-start>215:
        break
    res=check(case,start+232)
    if res is None:
        break
    if not res[2]:
        cert.append((case,"binomial" if not res[1] else "ordinary"))
print("Certified at arbitrary independent B,C,F, all 02-rows:",cert)
```

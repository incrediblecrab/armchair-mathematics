```python
from itertools import combinations, product
from collections import Counter
from math import comb

# Binary vectors use bit coordinates x1,x2,x3,x4; the marked planes are
# x1=0, x2=0, x3=0. The unique retained point on x1=x3=0 is 8.
E = frozenset(x for x in range(1,16) if x & 5 or x == 8)
planes = [frozenset(x for x in E if (x & n).bit_count()%2 == 0) for n in range(1,16)]
marked = {planes[i-1] for i in (1,2,4)}
lines = sorted({frozenset({x,y,x^y}) & E for x,y in combinations(E,2)}, key=sorted)
j = {L:sum(L <= H for H in marked) for L in lines}
n = tuple(Counter(j.values())[i] for i in range(3))
print("points, planes, line counts, plane incidences per line:",len(E),len(planes),n,
      Counter(sum(L<=H for H in planes) for L in lines))
# Necessary interval tests: [p,H] and [p,E] by summing the lower
# bounds for all lines through p; [L,E] by summing over planes through L.
def profile(ls):
    c=Counter(j[L] for L in ls)
    return tuple(c[i] for i in range(3))
ph={m:sorted({profile(L for L in lines if p in L and L<=H)
              for H in planes if (H in marked)==m for p in H}) for m in (False,True)}
pe=sorted({profile(L for L in lines if p in L) for p in E})
print("[p,H] profiles:",ph,"[p,E] profiles:",pe)
def bound(profiles,b):
    return max(sum(x*y for x,y in zip(row,b)) for row in profiles)
def C2(t): return t*(t-1)//2
def C3(t): return t*(t-1)*(t-2)//6
def VP(q,n,a,u,v,b):
    N=(q+1)*(q*q+1)
    S=[a-i*u-(q+1-i)*v for i in range(3)]
    V=a**3-3*u**3-(N-3)*v**3-sum(n[i]*(3*S[i]*t*t+2*q*t**3) for i,t in enumerate(b))
    P=C3(a-1)-3*C3(u)-(N-3)*C3(v)-sum(n[i]*((S[i]-1)*C2(t)+2*q*C3(t+1)) for i,t in enumerate(b))
    return V,P
print("seed",VP(2,n,2,1,0,(0,0,0)))
# Enumerate by b first. For fixed heights retain the exact quadratic
# forward difference of P to find the minimum over a without a linear scan.
from bisect import bisect_left
A=70
diffs=[C2(a-1) for a in range(1,A+2)]
counts=Counter()
near=[]
def record(row):
    near.append(row)
    near.sort()
    del near[12:]
for b in product(range(A//7+2),range(A//2+1),range(A//2+1)):
    ulo,vlo=bound(ph[True],b),bound(ph[False],b)
    base=max(1,bound(pe,b))
    # No upper cutoff on b is needed for flags; the box above is only a search window.
    if max(ulo,vlo,base)>A: continue
    asum=sum(m*C2(t) for m,t in zip(n,b))
    crit=1+bisect_left(diffs,asum)
    for v in range(vlo,(A+2*b[0])//3+1):
        for u in range(ulo,(A+2*b[2]-v)//2+1):
            lo=max(base,3*v-2*b[0],u+2*v-2*b[1],2*u+v-2*b[2],u,v)
            if lo>A: continue
            counts["height profiles"]+=1
            for priority in (True,False):
                l,h=(lo,min(A,3*u-2*b[2]-1)) if priority else (max(lo,3*u-2*b[2]),A)
                if l>h: continue
                counts["tuples",priority]+=h-l+1
                a=max(l,min(crit,h))
                V,P=VP(2,n,a,u,v,b)
                if P<0:
                    counts["negative profile minima",priority]+=1
                    record((P,-V,a,u,v,b,priority))
                elif P==0 and V>0:
                    counts["zero minima big",priority]+=1
print("necessary-test search",counts)
print("lowest negative minima, if any (P,-V,a,u,v,b,priority):",near)
```

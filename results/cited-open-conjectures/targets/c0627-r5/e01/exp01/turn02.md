```python
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import Counter

# For q=8d, every threshold vector rounds down componentwise to
# c_i=floor(C_i/d) <= 7, with sum(c) >= ceil(80-12+7/d) >= 69.
# An 8-witness in c scales to a q-witness in C. Find the exceptional boxes.
m=8
floor_sum=69

@lru_cache(None)
def canon(c):
    p=list(zip(c[::2],c[1::2]))
    def order(p):
        return tuple(v for a in sorted(p[:2])+sorted(p[2:5])+p[5:] for v in a)
    return min(order(p),order([(b,a) for a,b in p]))

def orbit(c):
    p=list(zip(c[::2],c[1::2]))
    for z in [p,[(b,a) for a,b in p]]:
        for p1,p2 in product(permutations(z[:2]),permutations(z[2:5])):
            yield tuple(x for ab in p1+p2+(z[5],) for x in ab)

@lru_cache(None)
def witness(c):
    A,B=c[::2],c[1::2]
    lo=max(0,5*m-sum(A)); hi=min(5*m,sum(B))
    for Y in sorted(range(lo,hi+1),key=lambda y:abs(2*y-lo-hi)):
        r=(-3*Y)%m
        for d6 in (r,r-m):
            if not -B[5]<=d6<=A[5]: continue
            opts=[]
            for i in range(5):
                h=(-Y-(d6 if i<2 else 0))%m
                opts.append([d for d in (h,h-m) if -B[i]<=d<=A[i]])
            for ds in product(*opts):
                ds=ds+(d6,)
                if sum(ds)!=5*m-2*Y: continue
                L=[max(0,-d) for d in ds]
                U=[min(b,a-d) for a,b,d in zip(A,B,ds)]
                rem=Y-sum(L)
                if rem<0 or Y>sum(U): continue
                out=[]
                for l,u,d in zip(L,U,ds):
                    z=min(rem,u-l);rem-=z
                    out.extend((l+z+d,l+z))
                assert rem==0 and sum(out)==5*m and all(0<=a<=b for a,b in zip(out,c))
                assert all((sum(out[2*i+int(not (i==j or (i==5 and j<2)))] for i in range(6)))%m==0 for j in range(5))
                return tuple(out)

bad=set()
seen=set()
def cover(c):
    c=canon(c)
    if c in seen: return
    seen.add(c)
    budget=sum(c)-floor_sum
    shrink=min(budget,7)
    while True:
        t=tuple(max(0,x-shrink) for x in c)
        w=witness(t)
        if w is not None: break
        if not shrink:
            bad.add(c);return
        shrink//=2
    for i,x in enumerate(w):
        if x and c[i]-x+1<=budget:
            cover(c[:i]+(x-1,)+c[i+1:])

cover((7,)*12)
maxbad=[]
dom=set()
# Maximal bad boxes suffice; compare across the full allowed symmetry group.
for c in sorted(bad,key=lambda c:(-sum(c),c)):
    if any(all(x<=y for x,y in zip(c,t)) for t in dom): continue
    maxbad.append(c)
    dom.update(orbit(c))
print("visited",len(seen),"bad nodes",len(bad),"maximal bad boxes up to symmetry",len(maxbad))
print("sums",sorted(Counter(map(sum,maxbad)).items()))
for c in maxbad[:100]:
    print("sum",sum(c),"pairs",list(zip(c[::2],c[1::2])))
```

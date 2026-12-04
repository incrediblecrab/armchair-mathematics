```python
from math import comb, isqrt
from itertools import groupby
from collections import Counter
from time import monotonic
import numpy as np

n,d = 8279,8276
start = monotonic()
def interval(a,b):
    return ((1<<(b-a+1))-1)<<a
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def ranges(m):
    return [(v[0],v[-1]) for _,g in groupby(enumerate(bits(m)),lambda x:x[1]-x[0])
            if (v:=[k for _,k in g])]
U=sum(interval(a,b) for a,b in [(287,2068),(2073,4000),(4279,6206),(6211,7992)])
c=[1]
for j in range(d):
    c.append(-c[-1]*(d-j)//(j+1))
def col(k,p):
    return tuple(c[k-t]%p if 0<=k-t<=d else 0 for t in range(4))
def band(p):
    a,r=divmod(d,p)
    assert a<p
    v=0
    for i in range(a+1):
        v |= interval(i*p,i*p+r+3)
    return v
B=1<<15
rep=sum(B**i for i in range(4))
high=(1<<14)*rep
def pack(v):
    return sum(int(x)<<(15*j) for j,x in enumerate(v))
def add(x,y,p):
    z=x+y
    return z-p*(((z+((1<<14)-p)*rep)&high)>>14)
def subs(v,p):
    a=np.empty(1<<len(v),dtype=np.int64)
    a[0]=0
    for i,x in enumerate(v):
        h=1<<i
        a[h:2*h]=add(a[:h],x,p)
    return a
def lift(mask,positions):
    return sum(1<<positions[j] for j in bits(mask))

# At 3989 each half has 27 independent bits. Reflection reverses the four
# coefficients; it does NOT identify any Boolean variables. In coordinates
# (v0+v3,v1+v2,v1-v2,v0-v3), negative reflection fixes the last two.
p=3989
m=U&band(p)
pos=[k for k in bits(m) if 2*k<n]
mir=[n-k for k in pos]
assert len(pos)==27 and set(pos+mir)==set(bits(m))
vec=[]
for k in pos:
    a,b,e,f=col(k,p)
    assert col(n-k,p)==(f,e,b,a)
    vec.append(pack([(a+f)%p,(b+e)%p,(b-e)%p,(a-f)%p]))
h=13
X,Y=subs(vec[:h],p),subs(vec[h:],p)
xr=X>>45
order=np.argsort(Y>>45,kind='stable')
yr=Y[order]>>45
yr=np.concatenate((yr,yr+p))
yp=np.tile(Y[order],2)
yi=np.tile(order,2)
xi=np.arange(len(X),dtype=np.int32)
solutions=[]
enumerated=0
for t in range(0,p,8):
    width=min(8,p-t)
    low=(t-xr)%p
    lo=yr.searchsorted(low)
    hi=yr.searchsorted(low+width)
    cnt=hi-lo
    off=np.cumsum(cnt)-cnt
    i=np.repeat(xi,cnt)
    j=lo[i]+np.arange(len(i))-off[i]
    V=add(X[i],yp[j],p)
    assert np.all(((V>>45)>=t)&((V>>45)<t+width))
    enumerated+=len(V)
    T=((V & ~(B*B-1)) | ((-(V&(B-1)))%p)
       | (((-((V>>15)&(B-1)))%p)<<15))
    o=np.argsort(V,kind='stable')
    ot=np.argsort(T,kind='stable')
    A=V[o]
    target=T[ot]
    first=A.searchsorted(target)
    found=np.flatnonzero(A[np.minimum(first,len(A)-1)]==target)
    for z,end in zip(found,A.searchsorted(target[found],'right')):
        u=ot[z]
        right=int(i[u]) | (int(yi[j[u]])<<h)
        for v in o[first[z]:end]:
            left=int(i[v]) | (int(yi[j[v]])<<h)
            solutions.append(lift(left,pos)|lift(right,mir))
assert enumerated==1<<27 and len(set(solutions))==len(solutions) and 0 in solutions
assert all(all(sum(col(k,p)[t] for k in bits(w))%p==0 for t in range(4)) for w in solutions)
U &= ~m
print("3989 exact labeled matches",len(solutions),"by number of occupied bits",
      sorted(Counter(w.bit_count() for w in solutions).items()),"seconds",round(monotonic()-start,1),flush=True)

# Extend every branch with the exact four-congruence join. Cache matches by
# target but retain all labeled realizations, including duplicate residue keys.
def extend(p,positions,previous):
    h=len(positions)//2
    L=subs([pack(col(k,p)) for k in positions[:h]],p)
    R=subs([pack(col(k,p)) for k in positions[h:]],p)
    o=np.argsort(L,kind='stable')
    A=L[o]
    rr=[(R>>(15*t))&(B-1) for t in range(4)]
    bs=band(p)
    cache={}
    ans=[]
    for w in previous:
        target=tuple((-sum(col(k,p)[t] for k in bits(w&bs)))%p for t in range(4))
        if target not in cache:
            T=sum(((z-r)%p)<<(15*t) for t,(z,r) in enumerate(zip(target,rr)))
            ix=np.argsort(T,kind='stable')
            T=T[ix]
            lo=A.searchsorted(T)
            hits=np.flatnonzero(A[np.minimum(lo,len(A)-1)]==T)
            match=[]
            for j,end in zip(hits,A.searchsorted(T[hits],'right')):
                for i in o[lo[j]:end]:
                    match.append(lift(int(i)|(int(ix[j])<<h),positions))
            cache[target]=match
        ans.extend(w|v for v in cache[target])
    assert 0 in ans
    return ans

primes=[q for q in range(d//3+1,d+1)
        if all(q%j for j in range(2,isqrt(q)+1))]
bands={q:band(q) for q in primes}
steps=[]
while monotonic()-start<248:
    options=[(v.bit_count(),-q,v) for q,b in bands.items() if (v:=U&b) and v.bit_count()<=38]
    if not options:
        break
    _,negq,v=min(options)
    q=-negq
    before=len(solutions)
    solutions=extend(q,list(bits(v)),solutions)
    U &= ~v
    steps.append((q,v.bit_count(),before,len(solutions)))
    if before>1 or len(solutions)>1:
        print("branch join",steps[-1],flush=True)

print("joins (prime, fresh bits, branches in, branches out)",steps)
print("remaining unassigned",U.bit_count(),ranges(U))
print("fixed-support branches",len(solutions))
if len(solutions)<=32:
    print("occupied among assigned bits",[list(bits(w)) for w in solutions])
print("next large-prime joins",sorted(((U&b).bit_count(),q) for q,b in bands.items() if U&b)[:12])
print("seconds",round(monotonic()-start,2))
```

```python
import marshal
exec(marshal.load(open('cfh_helpers.bin','rb')))
from math import comb
from functools import lru_cache as memo
@memo(None)
def pts(i,q):
    return i if q==1 else (q**i-1)//(q-1)
@memo(None)
def spanning(i,q,s):
    if s<i or s>pts(i,q): return 0
    return comb(pts(i,q),s)-sum(ga(i,j,q)*spanning(j,q,s) for j in range(i))
@memo(None)
def liftlower(i,q,k,d):
    # In a free lift by k, any set of nullity < k is a Boolean flat.
    # Otherwise a flat must already be a flat of the original matroid.
    assert d<min(pts(i,q),i+k)
    b=sum(ga(i,j,q)*spanning(j,q,d) for j in range(max(0,d-k+1),min(d,i)+1))
    j=d-k
    if 0<=j<i and pts(j,q)>=j+k:
        return b,j,ga(i,j,q)
    return b,0,0
@memo(None)
def lf(i,q,k,r=0,h=False):
    if not r: r=min(pts(i,q),i+k)
    if r==0: return (1,)
    e=r-int(h)
    a=[0]*(e//2+1)
    for d in range(r):
        b,j,g=liftlower(i,q,k,d)
        v=[b*x for x in ff(d,0,1,1)]
        if g:
            for t,x in enumerate(lf(j,q,k)): v[t]+=g*x
        addprod(a,v,gg(e-d),(-1)**(r-d+1))
    return tuple(a)
def go():
    best=(1,None); n=0
    for q in (2,3,7,31,257):
        for i in [3,4,5,6,7,8,10,12,16,20,30,50]:
            for k in (1,2,3,4,5,8,12,20):
                for r in sorted(set([5,7,min(i+k,pts(i,q),22),min(i+k,pts(i,q),i//2+k+1,22)])):
                    if r>min(i+k,pts(i,q)): continue
                    v=lf(i,q,k,r,True)
                    a=roots(v); n+=1
                    if any(abs(x.imag)>1e-7*abs(x) for x in a): return 'candidate',q,i,k,r,v
                    a=sorted(-x.real for x in a)
                    w=min((y-x)/y for x,y in zip(a,a[1:]))
                    if w<best[0]: best=w,(q,i,k,r)
    return n,best
print(go())
```

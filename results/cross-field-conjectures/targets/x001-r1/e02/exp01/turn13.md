```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import base64, json, zlib
from fractions import Fraction as F
from itertools import permutations, product
from math import isqrt
import numpy as np

# Independent, entirely rational check of the whole non-small-tilt range.
# Use one common tangent line to sqrt(1+t^2) on each interval: upper
# bounds below this line at both endpoints suffice by convexity of F(t).
blob = 'c-oDUTMES>3`95NhZD-BdlC1)jdFc8#?b~TSU8!UBuxn+#o#(Qha?^voxZ%;_{c`h)FzH>)W<=iTUYw$^G5ZavawGlCJ2YS!$jW6e9~wv%Qo|!tt)-+yv4d7XyIKVa&b&$LfeFCZwbFy_Ma8D%q<P`t%JB0>4ha6a>8ZYrKMjSmvVIbGSp$V$KHwhi(oBX)iJqD*$rQQMKoNuQ8sI3u&h+eMK;GVWH$Ev08{Jr&j'
reps = json.loads(zlib.decompress(base64.b85decode(blob)))
R = np.array(sorted(v for v in product((-1,0,1),repeat=4)
                    if sum(x!=0 for x in v) in (2,4)
                    and next(x for x in v if x)==1),dtype=np.int64)
S = np.array([(1,)+s for s in product((-1,1),repeat=3)],dtype=np.int64)
D = 1 << 22

def ceil(x):
    return -(-x.numerator//x.denominator)

def canonical(v):
    return tuple(map(int,v if next(x for x in v if x)>0 else -v))

def models():
    for rid,(den,ww) in enumerate(reps):
        ids=np.flatnonzero(ww)
        if len(ids)<4: continue
        H=R[ids].T
        w=np.array(ww,dtype=np.int64)[ids]
        assert max(abs(S@H)@w)==den
        def signature(A):
            return sorted((canonical(v),int(z)) for v,z in zip(A.T,w))
        base=signature(H)
        group=[(list(p),s) for p in permutations(range(4)) for s in S
               if signature(H[list(p)]*s[:,None])==base]
        seen=set(); signs=[]
        for s in S:
            if tuple(s) not in seen:
                signs.append(s)
                seen.update(canonical(s[p]*e) for p,e in group)
        assert len(seen)==8
        yield rid,den,H,w,signs

ts=sorted(set([F(1,q) for q in (128,96,64,48,32,24,16,12,8,6,5,4,3,2,1)]
              +[F(2,5),F(3,5),F(2,3),F(4,5)]))
targets={t:[] for t in ts}
for a,b in zip(ts,ts[1:]):
    h=2*a*b/(a+b)
    # Choose the rational unit vector (c,s) near the tangent of slope h.
    # Only c^2+s^2=1 is needed for validity, not accuracy of that choice.
    k=1<<20
    n,m=h.numerator,h.denominator
    z=F(k*n,k*m+isqrt(k*k*(n*n+m*m)))
    c,s=(1-z*z)/(1+z*z),2*z/(1+z*z)
    assert c*c+s*s==1
    for t in (a,b): targets[t].append(c+s*t)

def polygon(t,growth):
    z=[F(0),t/128]
    while z[-1]<1: z.append(min(F(1),growth*z[-1]))
    xy=[]
    for a,b in zip(z,z[1:]):
        x,y=(1-a*b)/(1+a*b),(a+b)/(1+a*b)
        assert all((1-v*v)*x+2*v*y==1+v*v for v in (a,b))
        xy.append((ceil(D*x),ceil(D*y)))
    assert all(0<=x<=D and 0<=y<=D for x,y in xy)
    # The reflected rounded vertices contain each original intersection
    # in their convex hull (it belongs to the corresponding rectangle).
    return np.array(xy,dtype=np.int64)

def upper(X,Y,w):
    n=X*X+Y*Y
    k=np.sqrt(n).astype(np.int64)
    k+=k*k<n
    assert np.all(k*k>=n)
    return k@w

def check(t,P,model):
    rid,den,H,w,XS=model
    p,q=t.numerator,t.denominator
    assert (4*q*D)**2+(4*p*D)**2<2**63-2**33
    limit=den*q*D*min(targets[t])
    limit=limit.numerator//limit.denominator
    absH=abs(H)
    mass=absH@w
    n=len(P)
    for start in range(0,n**4,24000):
        ids=np.stack(np.unravel_index(np.arange(start,min(start+24000,n**4)),(n,)*4),axis=1)
        x,y=P[:,0][ids],P[:,1][ids]
        totalY=p*(y@mass)
        for sx in XS:
            X=q*((x*sx)@H)
            need=abs(X)@w+totalY>limit
            if not need.any(): continue
            X,ym=X[need],p*y[need]
            rem=upper(X,ym@absH,w)>limit
            if not rem.any(): continue
            X,ym=X[rem],ym[rem]
            for sy in S:
                if np.any(upper(X,(ym*sy)@H,w)>limit): return False
    return True

cases=list(models())
assert len(cases)==17
failed=[]
for t in ts:
    remaining=cases[:]
    for g in (F(3,2),F(4,3),F(5,4)):
        P=polygon(t,g)
        remaining=[model for model in remaining if not check(t,P,model)]
        if not remaining: break
    failed.extend((str(t),model[0]) for model in remaining)
    print("t",str(t),"last growth",str(g),"quadrant vertices",len(P),
          "integer-certified representatives",len(cases)-len(remaining),"/",len(cases),
          "remaining",[m[0] for m in remaining],flush=True)
print("Intervals",len(ts)-1,"representatives",len(cases),
      "unresolved endpoint/representative pairs",failed,flush=True)
```

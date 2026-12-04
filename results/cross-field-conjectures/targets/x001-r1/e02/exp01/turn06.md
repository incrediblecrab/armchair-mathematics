```python
from fractions import Fraction as Q
from itertools import product
from collections import Counter
import numpy as np

specs = {
 15:(6,{5:1,9:1,10:1,11:1,17:1}),
 16:(8,{9:1,10:1,11:2,18:1,19:1}),
 17:(8,{9:1,10:1,11:1,13:1,17:1,18:1}),
 18:(10,{9:1,10:1,15:1,16:1,18:1,19:1}),
 19:(12,{9:1,10:1,13:2,15:1,16:1,18:2}),
 20:(14,{9:1,10:2,11:2,12:2,16:1,19:2}),
 21:(8,{1:1,3:1,5:1,9:1,11:1,13:1,17:1}),
 22:(10,{5:1,7:1,10:1,11:1,15:1,17:1,19:1}),
 23:(12,{5:1,9:1,10:2,11:2,12:1,16:1,19:1}),
 24:(16,{7:1,9:1,10:2,15:1,16:2,18:2,19:1}),
 25:(10,{4:1,5:1,9:1,10:1,11:1,13:1,15:1,18:1}),
 26:(12,{6:1,7:1,9:1,10:1,15:1,16:1,18:1,19:1})
}
R = np.array(sorted(v for v in product((-1,0,1),repeat=4)
                    if sum(x!=0 for x in v) in (2,4)
                    and next(x for x in v if x)==1),dtype=int)

# Inspect the leading curvature at an exact optimal face of the Alice cube.
# z_i=0 means free, z_i=+-1 means fixed at a pole. Bob columns with zero
# longitudinal field form a second free block, disjoint from the first.
# For either block the near-pole completion of squares leads to the
# perspective sum sum_k (a_k . sin phi)^2/(c_k+a_k . cos phi).
# This diagnostic alone does not provide a uniform small-t remainder.
def blocks(B,z,den):
    field=z@B
    if sum(abs(field))!=den:
        return None
    F=z==0
    Z=field==0
    assert not np.any(B[F][:,Z])
    L=(abs(field[~Z]), (B[F][:,~Z]*np.sign(field[~Z])).T)
    C=z[~F]*(B[~F][:,~Z]@np.sign(field[~Z]))
    H=B[~F][:,Z]*z[~F,None]
    for c,A in (L,(C,H)):
        assert np.all(c>=abs(A).sum(1)) and not np.any(A.sum(0))
    return L,(C,H)

def csbound(c,A):
    # Cauchy-Schwarz with weights |a_i|(1+sign(a_i) cos(phi_i)).
    # Extra denominator slack c-||a||_1 gives the factor 2m/(c+m).
    m=abs(A).sum(1)
    g=[Q(2*int(n),int(n+b)) if n else Q(0) for n,b in zip(m,c)]
    return sum(f*int(n) for f,n in zip(g,m))+sum(
        abs(sum(f*int(a) for f,a in zip(g,col))) for col in A.T)

def grid(c,A):
    n=A.shape[1]
    if not n:
        return 0.
    # Include logarithmic pole approaches as well as interior directions.
    rng=np.random.default_rng(746+n)
    x=rng.uniform(-np.pi,np.pi,(4000,n))
    h=10**rng.uniform(-5,-1,(2000,1))
    u=rng.integers(0,2,(2000,n))*np.pi+h*rng.normal(size=(2000,n))
    ang=np.r_[x,u]
    v=np.cos(ang)@A.T+c
    w=(np.sin(ang)@A.T)**2
    return np.divide(w,v,out=np.zeros_like(w),where=v>1e-12).sum(1).max()

for rid,(den,sp) in specs.items():
    B=(R[list(sp)].T*np.array(list(sp.values())))
    results=[]
    for z0 in product((-1,0,1),repeat=4):
        if not any(z0) or next(x for x in z0 if x)<0:
            continue
        z=np.array(z0)
        pair=blocks(B,z,den)
        if pair is None:
            continue
        cb=sum(csbound(*blk) for blk in pair)/den
        est=sum(grid(*blk) for blk in pair)/den
        results.append((cb,est,z0,tuple(blk[1].shape[1] for blk in pair)))
    worst=max(results,key=lambda v:v[1])
    print("id",rid,"tight Alice faces",len(results),
          "exact CS bound / beta",str(max(v[0] for v in results)),
          "sampled curvature / beta",round(worst[1],6),
          "at face",worst[2],"block dimensions",worst[3],
          "CS inconclusive",sum(v[0]>=1 for v in results),flush=True)
```

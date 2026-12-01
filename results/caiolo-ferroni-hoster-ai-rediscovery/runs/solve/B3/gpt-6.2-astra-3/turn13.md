```python
from math import comb
from fractions import Fraction
import numpy as np

def mask_orbit_reps(perms):
    n=len(perms[0])
    maps=[]
    for p in perms:
        f=[0]*(1<<n)
        for t in range(1,1<<n):
            bit=t&-t
            f[t]=f[t^bit] | (1<<p[bit.bit_length()-1])
        maps.append(f)
    seen=bytearray(1<<n)
    reps=[]
    for t in range(1<<n):
        if seen[t]:continue
        queue=[t]; seen[t]=1;reps.append(t)
        for u in queue:
            for f in maps:
                v=f[u]
                if not seen[v]:queue.append(v);seen[v]=1
    return reps

inside=mask_orbit_reps([[((x^(((x>>a)&1)<<b))-1) for x in range(1,16)]
                        for a in range(4) for b in range(4) if a!=b])
outside=mask_orbit_reps([[x^(1<<a) for x in range(16)] for a in range(4)])
print("orbit representatives:",len(inside),len(outside),flush=True)

layers=[[0]]
for i in range(5):
    bigger=set()
    for U in layers[i]:
        points=[0]+[v for v in range(1,32) if U&(1<<(v-1))]
        for x in range(1,32):
            if not (U&(1<<(x-1))):
                bigger.add(U|sum(1<<((v^x)-1) for v in points))
    layers.append(sorted(bigger))
sub={W:[[U for U in layer if (U&W)==U] for layer in layers[:i]]
     for i in range(1,6) for W in layers[i]}
print("subspace counts:",list(map(len,layers)),flush=True)

T=np.array(outside,dtype=np.int64)<<15
ones=np.ones_like(T)
num=0
minD=None;minR=None
for A in inside:
    M=A|T
    F={0:[ones]}
    for j in range(1,6):
        degree=j-(j==5)
        for W in layers[j]:
            active=ones.astype(bool)
            for U in sub[W][-1]:
                active &= (M&(W^U))!=0
            coeff=[np.zeros_like(T) for _ in range(degree//2+1)]
            for i,us in enumerate(sub[W]):
                d=degree-i
                for h in range(i//2+1):
                    total=sum(F[U][h] for U in us)
                    for k in range(d//2+1):
                        coeff[h+k]+=((-1)**(j-1-i+k)*comb(d-k,k))*total
            F[W]=[x*active for x in coeff]
    a,b,c=F[layers[-1][0]]
    I=np.flatnonzero(active)
    if not len(I):continue
    D=(b*b-4*a*c)
    idx=I[np.argmin(D[I])]
    if minD is None or D[idx]<minD[0]:
        minD=(int(D[idx]),int(M[idx]),int(a[idx]),int(b[idx]),int(c[idx]))
    for idx in I:
        z=Fraction(int(D[idx]),int(b[idx])**2)
        if minR is None or z<minR[0]:
            minR=(z,int(M[idx]),int(a[idx]),int(b[idx]),int(c[idx]))
    num+=len(I)
    if np.any(D[I]<0): print('counterexample',minD,flush=True);break
print("rank-five pairs:",num,"min discriminant:",minD,"min relative:",minR)
```

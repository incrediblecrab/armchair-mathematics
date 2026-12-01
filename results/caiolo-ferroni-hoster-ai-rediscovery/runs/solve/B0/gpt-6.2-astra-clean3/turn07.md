```python
import itertools, math, random, time
from functools import lru_cache
import numpy as np
start=time.monotonic(); random.seed(885271)
@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@lru_cache(None)
def U(d):
    return [(-1)**i*math.comb(d-i,i) for i in range(d//2+1)]
def stat(g):
    u=(math.log(g[0])-math.log(g[-1]))/(len(g)-1)
    z=np.roots([math.exp(math.log(v)+i*u-math.log(g[0])) for i,v in reversed(list(enumerate(g)))])
    if max(abs(z.imag))>1.e-6:return -float(max(abs(z.imag)))
    z=sorted(abs(z.real));return min(b/a for a,b in zip(z,z[1:]))
# spine = projective geometry over subfield, or a Boolean basis (qa=1),
# or no points (qa=0). Quotient = projective subgeometry or basis.
def fibr(a,b,qa,qb,q,cap):
    types=sorted([(i,0) for i in range(1+a) if i==0 or qa]+[(i,j) for i in range(a+1) for j in range(1,b+1)],key=sum)
    types=[t for t in types if sum(t)<cap]+[(a,b)]
    R=[min(sum(t),cap) for t in types]
    A=[[0]*(r//2+1) for r in R];A[0][0]=1
    for j,(s,t) in enumerate(types[:-1]):
        for i in range(j+1,len(types)):
            x,y=types[i]
            if x<s or y<t:continue
            last=i==len(types)-1
            if last:v=1
            elif not y:v=Q(a-s,x-s,qa)
            else:v=Q(a-s,x-s,q)*Q(b-t,y-t,qb)*q**((a-x)*(y-t))
            d=R[i]-R[j]
            coef=v if d%2 else -v
            for k,c in enumerate(U(d-last)):
                m=c*coef
                for l,p in enumerate(A[j]):A[i][k+l]+=m*p
    return A[-1][:((cap-1)//2+1)]
best=(float('inf'),);count=0
while time.monotonic()-start<210:
    a=random.randint(1,13);b=random.randint(1,13);p=random.choice([2,3,7,13,31])
    m=random.choice([1,2,3,4,6,8,12])
    div=[p**e for e in range(1,m+1) if m%e==0]
    qa=random.choice([0,1]+div);qb=random.choice([1]+div);q=p**m
    if a+b<5:continue
    cap=random.randint(5,min(a+b,22))
    g=fibr(a,b,qa,qb,q,cap);v=stat(g);count+=1
    if v<best[0]:best=v,(a,b,qa,qb,q,cap)
    if v<0:
        print("candidate",best,"digits",len(str(g[0])));break
print("projective fibers",count,best)
```

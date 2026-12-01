```python
from pathlib import Path
src = r'''
def cone(A,k,q):
    # All projective points of a k-space, and all fibers over base points.
    # Row (a,b) describes a subflat with kernel dimension a and base type b.
    R,Z,W=A
    m=len(R)
    r=tuple(a+t for a in range(k+1) for t in R)
    z=np.zeros((len(r),len(r)),dtype=object)
    w=z.copy()
    for a in range(k+1):
        for i in range(a+1):
            d=a-i
            g=gaussian(a,i,q)
            ix=np.s_[a*m:(a+1)*m,i*m:(i+1)*m]
            z[ix]=Z*np.array([g*q**(d*t) for t in R],dtype=object)
            w[ix]=W*np.array([[g*q**(d*(d-1)//2+d*t)] for t in R],dtype=object)
    return r,z,w
'''
with Path('dual_search.py').open('a') as f:f.write(src)
from dual_search import *
A=cone(uniform(5,9),3,13)
print("Cone inverse identity:",np.array_equal(A[2],fromZ(*A[:2])[2]))
rng=random.Random(926)
best={}
for it in range(2600):
    d=rng.randint(5,13)
    j=rng.randint(2,d)
    q=rng.choice([2,3,7,31,127,1009,65537])
    n=rng.choice([j,j+2,2*j,10*j,10**3,10**7])
    t=rng.randrange(3)
    A=[lambda:uniform(j,n),lambda:pg(j,q),lambda:affine(j,q)][t]()
    desc=[('UPA'[t],j,n if t==0 else q)]
    for k in range(rng.randint(1,3)):
        u=rng.randint(1,max(2,d-j+2))
        if (len(A[0])*(u+1))**2>16000:break
        q2=rng.choice([2,3,11,101,1009,65537,10**9+7])
        t2=rng.randrange(4)
        n2=rng.choice([u,u+3,10*u,10**4,10**8])
        if t2==0:A=cone(A,u,q2)
        else:
            B=[None,lambda:uniform(u,n2),lambda:pg(u,q2),lambda:affine(u,q2)][t2]()
            A=prod(A,B)
        desc.append(('CUPA'[t2],u,n2 if t2==1 else q2))
        j=min(d,j+u)
        A=trunc(A,j)
        desc.append(('T',j))
    if j<5:continue
    g=gamma(hstar(A)); score,rt=stats(g)
    if score<best.get(j,(10000,))[0]:
        best[j]=(score,desc,g)
print("Lowest relative gamma-root gaps (screen only; cone parameters unrestricted):")
for j,(s,d,g) in sorted(best.items()): print(j,round(s,6),d, (g if s<0 else ''))
```


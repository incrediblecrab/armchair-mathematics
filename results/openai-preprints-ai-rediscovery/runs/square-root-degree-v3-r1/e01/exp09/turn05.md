```python
from math import comb
from fractions import Fraction as F
from itertools import combinations, product
import numpy as np
from scipy.optimize import linprog

# At e=all ones the orientation is a dictator. For |S|=3 and S
# unanimous, changing one outside e-bit changes the S-coefficient by
# a multiple of 9/4: its normalized difference is affine on the three
# inside bits, and at their origin/singletons has denominator dividing
# 12. Since its absolute change is <=2, it is unchanged, hence zero.
b=5
masks=np.arange(32)
pop=np.array([i.bit_count() for i in range(32)])
H=1-2*(pop[masks[:,None]&masks[None,:]]%2)
chunks=[]
for lo in range(0,65536,1024):
    v=1-2*((np.arange(lo,lo+1024)[:,None]>>np.arange(16))&1)
    w=np.column_stack((v,-v[:,::-1]))@H
    w=w[w[:,31]==0]
    assert np.all(w%8==0)
    chunks.append(w//8)
W=np.vstack(chunks)
cubic=pop==3
A=W[np.all(W[:,cubic]%3==0,axis=1)]
assert len(A)==10 and np.all(A[:,cubic]==0)

def K(a,j,u,p):
    return sum(comb(j,l)*comb(a-j,u-l)*p**l*(-1)**(u-l)
               for l in range(max(0,u+j-a),min(j,u)+1))

terms=[(s,u,v) for s in (1,3) for u in range(s+1) for v in range(6-s)
       if u+v>(7-s)//2]
weights=[comb(5,t)*3**(5-t) for t in range(6)]
# Compare the two local constraints; seek the simplest certificate
# (not the best bound). Degree-7 granularity gives L in (3/64)Z.
target=F(171,64)
for strong in (False,True):
    base=[]; dirs=[]; counts=[]
    for t in range(6):
        j=pop[masks&((1<<t)-1)]
        T=W[:,cubic&(j==3)]
        A=W[np.all((T==0) if strong else (T%3==0),axis=1)]
        counts.append(len(A))
        keys=[(s,l) for s in (1,3) for l in range(max(0,t+s-5),min(t,s)+1)]
        Z=np.unique(np.column_stack([A[:,(pop==s)&(j==l)].sum(axis=1)
                                     for s,l in keys]),axis=0)
        base.append(Z@np.array([3**l if s==1 else 0 for s,l in keys]))
        dirs.append(Z@np.array([[K(s,l,u,1)*K(5-s,t-l,v,3) if ss==s else 0
                                 for ss,u,v in terms] for s,l in keys]))
    ac=np.vstack(dirs)
    ab=np.concatenate(base)
    am=np.repeat(-np.eye(6),list(map(len,base)),axis=0)
    print("strong",strong,"table counts",counts,flush=True)
    for count in range(len(terms)+1):
        best=None
        for support in combinations(range(len(terms)),count):
            res=linprog(weights+[0]*count,A_ub=np.column_stack((am,ac[:,support])),
                        b_ub=-ab,bounds=(None,None),method="highs")
            assert res.success
            if res.fun>=float(target)*4096-1e-8: continue
            for scale in range(1,257 if best is None else best[0][0]+1):
                center=np.rint(scale*res.x[6:]).astype(int)
                shifts=product((-1,0,1),repeat=count) if scale<=24 else [tuple([0]*count)]
                success=False
                for shift in shifts:
                    coeff=center+np.array(shift,dtype=int)
                    maxima=[int(np.max(scale*v+g[:,support]@coeff)) for v,g in zip(base,dirs)]
                    U=F(sum(w*m for w,m in zip(weights,maxima)),4096*scale)
                    if U<target:
                        key=(scale,sum(abs(int(a)) for a in coeff),U)
                        if best is None or key<best[0]:
                            best=(key,[(terms[i],int(a)) for i,a in zip(support,coeff)],maxima)
                        success=True
                if success: break
        if best is not None:
            print("certificate",best,flush=True)
            break

# Independent endpoint calculation for six triples of degree four.
# For b_i(e)=2 * orientation singleton coefficient, let A=b_i(0),
# B=b_i({i}), and D be the sum of its outside slopes at e_i=0.
# At all ones b_i=B+3D. The exact score contribution is 3(A+B+D)/8.
for A,B in product(range(-2,3),repeat=2):
    for D in range(-4,5):
        if abs(B+3*D)<=2:
            assert A+B+D<=abs(A)+abs(B+3*D)
print("six-triple endpoint bound: (3/8)*(2+2) = 3/2, attained by majority of one triple")
```

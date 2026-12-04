```python
from itertools import combinations, product
from fractions import Fraction as Q
import numpy as np
import sympy as sp
from scipy.optimize import linprog

n=9
full=2**n-1
def canon(a):
    return (a,1) if a.bit_count()<=4 else (a^full,-1)
def pair(a,b):
    a,e=canon(a); b,f=canon(b)
    i,j=sorted((a.bit_count(),b.bit_count()))
    return (i,j,(a&b).bit_count()),e*f
keys=[(i,j,k) for i in range(5) for j in range(i,5) for k in range(i+1)]
ix={k:i for i,k in enumerate(keys)}
def compositions(t,k):
    if k==1:
        yield (t,); return
    for j in range(t+1):
        for rem in compositions(t-j,k-1): yield (j,)+rem
def config(blocks):
    a=b=c=p=0
    for j,h in enumerate(blocks):
        v=((1<<h)-1)<<p; p+=h
        if j&1: a|=v
        if j&2: b|=v
        if j&4: c|=v
    return a,b,c
reps={}
for count in compositions(n,8):
    a,b,c=config(count)
    for s,t in product([1,-1],repeat=2):
        u=[0]*len(keys)
        for v,x,y in [(-s,a,b),(-t,b,c),(-s*t,a,c)]:
            k,e=pair(x,y); u[ix[k]]+=v*e
        reps.setdefault(tuple(u),(a,b,c,s,t))
U=sorted(reps)

# r_{ijk} = coordinate-permutation average of c_S c_T, |S|=i, |T|=j, |S∩T|=k.
S=[s for s in range(2**n) if s.bit_count() in (1,3)]
def ck(s,t):
    i,j=sorted((s.bit_count(),t.bit_count()))
    return i,j,(s&t).bit_count()
K=sorted({ck(s,t) for s in S for t in S})
def G(a,b):
    g=[0]*len(K)
    for s in S:
        for t in S:
            g[K.index(ck(s,t))]+=(-1)**(((s&a).bit_count()+(t&b).bit_count())%2)
    return g
rows=[]
for i,j,k in keys:
    a=(1<<i)-1
    b=((1<<k)-1)|(((1<<(j-k))-1)<<i)
    rows.append(G(a,b))
R=sp.Matrix(rows)
def affine(const,lin):
    return sp.Matrix([const,*lin])
D=[affine(1,-R[ix[i,i,i],:]) for i in range(4)]
tri=[affine(1,-(sp.Matrix([u])*R)) for u in U]
q=[n*(n-1) if k==(1,1,0) else n if k==(1,1,1) else 0 for k in K]
w={756:sp.Rational(36,7*16),827:sp.Rational(108,7*16),
   892:sp.Rational(2664,49*16),893:sp.Rational(36,7*16)}
goal=affine(sp.Rational(18,7),[-v for v in q])
res=goal-sum((v*tri[j] for j,v in w.items()),sp.zeros(len(K)+1,1))
coef,params=sp.Matrix.hstack(*D).gauss_jordan_solve(res)
assert params.rows==0 and sp.Matrix.hstack(*D)*coef==res
print("Fourier orbit order:",K)
print("diagonal coefficients (1-f(x)^2), |x|=0..3:",list(coef))
for j,v in w.items():
    a,b,c,s,t=reps[U[j]]
    print("triangle weight, masks, pair signs:",v,(a,b,c),(s,t,s*t),
          "; reduced linear form:",[(z,k) for z,k in zip(U[j],keys) if z])
print("exact affine identity verified")

# Seek a sparser certificate with some slack, using only triangles through
# a small fixed list of layers. Distinct projected rays are enough here.
Tm=np.array([list(v) for v in tri],dtype=float)
Dm=np.array([list(v) for v in D],dtype=float)
J=[j for j in range(len(U)) if sum(abs(z) for z in U[j])==3]
def test(js):
    M=Tm[js]
    h=linprog(-np.array(q,float),A_ub=-M[:,1:],b_ub=M[:,0],
              A_eq=-Dm[:,1:],b_eq=Dm[:,0],bounds=(None,None),method="highs")
    return -h.fun if h.success else float("inf")
from itertools import chain
for h in (1,2,3):
    for js in combinations(w,h):
        ub=test(list(js))
        if ub<=3+1e-8: print("subset works:",js,Q(ub).limit_denominator())
```


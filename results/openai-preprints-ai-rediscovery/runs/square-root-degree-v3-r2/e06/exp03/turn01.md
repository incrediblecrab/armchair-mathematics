```python
from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter
import numpy as np
from scipy.optimize import linprog

n=9
N=1<<n
full=N-1
cube=range(N)
xs=[[1-2*((a>>i)&1) for i in range(n)] for a in cube]
# W=243v, so every Walsh vector of v is an exact rational vector.
W=np.array([[(81-4*sum(x)**2)*xi+18*sum(x) for xi in x] for x in xs],dtype=np.int64)
H=np.array([[(-1)**((a&s).bit_count()) for a in cube] for s in cube],dtype=np.int64)
B=H@W
assert np.all((W*W).sum(axis=1)==243**2)
assert all(not B[s].any() for s in cube if s.bit_count() not in (1,3))
assert all(sum(int(B[s]@B[s^t]) for s in cube)==(N*243)**2*(t==0) for t in cube)
A=Q(sum(int(B[1<<i].sum()) for i in range(n)),3*N*243)
print("Gram projection:",A,A*A-3,flush=True)

# Pair moments in the evaluation basis, reducing f(-x)=-f(x) and S_9.
def canon(a):
    return (a,1) if a.bit_count()<=4 else (a^full,-1)
def pair(a,b):
    a,e=canon(a); b,f=canon(b)
    i,j=sorted((a.bit_count(),b.bit_count()))
    return (i,j,(a&b).bit_count()),e*f
reps={}
for a in cube:
    for b in cube:
        k,e=pair(a,b)
        if e==1 and k not in reps: reps[k]=(a,b)
keys=sorted(reps)
ix={k:i for i,k in enumerate(keys)}
m=len(keys)
def add(row,c,a,b):
    k,e=pair(a,b)
    row[ix[k]]+=c*e
def rep_masks(d):
    return [sum(1<<i for i in ss) for ss in combinations(range(n),d)]
E=[]; r=[]
for k,(a,b) in reps.items():
    if a==b:
        v=np.zeros(m,int); add(v,1,a,b); E.append(v); r.append(1)
    # Adjacency has eigenvalues 7,3 on odd cubics: (T-7)(T-3)=0.
    for a,b in [(a,b),(b,a)]:
        v=np.zeros(m,int); add(v,30,a,b)
        for mask in rep_masks(1): add(v,-10,a^mask,b)
        for mask in rep_masks(2): add(v,2,a^mask,b)
        E.append(v); r.append(0)
# Triangle inequalities are fourth-order SOS: the sign-compatible
# 1+ab+bc+ac equals (1+ab+bc+ac)^2/4 modulo evaluated Boolean identities.
def compositions(t,k):
    if k==1:
        yield (t,); return
    for j in range(t+1):
        for rem in compositions(t-j,k-1): yield (j,)+rem
def config(blocks,bits):
    masks=[0]*bits
    p=0
    for j,count in enumerate(blocks):
        v=((1<<count)-1)<<p; p+=count
        for i in range(bits):
            if (j>>i)&1: masks[i]|=v
    return masks
ineq=set()
for blocks in compositions(n,8):
    a,b,c=config(blocks,3)
    for s,t in product([1,-1],repeat=2):
        v=np.zeros(m,int)
        add(v,-s,a,b); add(v,-t,b,c); add(v,-s*t,a,c)
        ineq.add(tuple(v))
U=np.array(sorted(ineq)); d=np.ones(len(U))
# 4A=sum_i f(e_i)-3f(0).
v=np.zeros(m,int)
for a,s in [(0,-3)]+[(1<<i,1) for i in range(n)]:
    for b,t in [(0,-3)]+[(1<<i,1) for i in range(n)]:
        add(v,s*t,a,b)
sol=linprog(-v,A_eq=E,b_eq=r,A_ub=U,b_ub=d,bounds=(None,None),method="highs")
print("pairs, triangle constraints, success:",m,len(U),sol.message)
if sol.success:
    print("upper bound on A² (numerical):",-sol.fun/16)
    print("primal:",[str(Q(x).limit_denominator(100000)) for x in sol.x])
    print("nonzero dual terms:",[(i,str(Q(x).limit_denominator(100000))) for i,x in enumerate(sol.ineqlin.marginals) if abs(x)>1e-8])
```


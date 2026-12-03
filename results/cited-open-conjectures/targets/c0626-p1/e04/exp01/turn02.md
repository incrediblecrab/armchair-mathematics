```python
from math import comb
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog

# Necessary conditions on the entire projected search, not just a sample.
# Take a dimension-7 subcode C of the projected affine relation space.
# K is the kernel on C of the tag functional. Distinguish zero/nonzero tag.
n = 14
types = [(n-i-j,i,j) for i in range(n+1) for j in range(i,n-i+1)]
zero = (n,0,0)
def orbit(t):
    return 1 if t[1]==t[2] else 2
def multin(t):
    return comb(n,t[0])*comb(n-t[0],t[1])

# H[s,t] is twice the real character sum over all dual words of type s
# for one fixed primal word of type t, aggregated over the sign orbit of s.
# Compute in Z[omega] using coordinates a+b*omega.
H = np.zeros((len(types),len(types)), dtype=np.int64)
for j,t in enumerate(types):
    poly = {(0,0):(1,0)}
    for g,m in enumerate(t):
        for _ in range(m):
            q = defaultdict(lambda:[0,0])
            for (u,v),(a,b) in poly.items():
                for h in range(3):
                    r = g*h % 3
                    c,d = [(a,b),(-b,a-b),(b-a,-a)][r]
                    p = q[u+(h==1),v+(h==2)]
                    p[0] += c
                    p[1] += d
            poly=q
    for i,(_,u,v) in enumerate(types):
        a,b = poly[u,v]
        H[i,j]=(2*a-b)*orbit(types[i])
assert np.all(H[:,0]==[2*orbit(t)*multin(t) for t in types])

for nonzero_tag in (False,True):
    sizeC=3**7
    sizeK=sizeC//(3 if nonzero_tag else 1)
    var=[(k,j) for k in range(1+int(nonzero_tag)) for j,(a,b,c) in enumerate(types)
         if (b-c)%3==0 and
         ((k==0 and 15 not in (b+2*c,2*b+c)) or (k==1 and b!=c))]
    kvec=np.array([k for k,j in var])
    full=H[:,[j for k,j in var]]
    # MacWilliams enumerators of C^perp and K^perp \ C^perp.
    transforms=[full]
    if nonzero_tag:
        transforms.append(full*np.where(kvec==0,2,-1))
    ub=[]; rhs=[]
    for T in transforms:
        for i,t in enumerate(types):
            scale=max(1,int(np.max(abs(T[i]))))
            ub.append(-T[i]/scale)
            rhs.append(0)
            ub.append(T[i]/scale)
            rhs.append(2*sizeC*multin(t)*orbit(t)/scale)
    eq=[np.array([types[j]==zero and k==0 for k,j in var],dtype=float),
        (kvec==0).astype(float)]
    erhs=[1,sizeK]
    if nonzero_tag:
        eq.append((kvec==1).astype(float))
        erhs.append(sizeC-sizeK)
    res=linprog(np.zeros(len(var)),A_ub=ub,b_ub=rhs,A_eq=eq,b_eq=erhs,
                bounds=[(0,orbit(types[j])*multin(types[j])) for k,j in var],
                method='highs')
    print("nonzero tag",nonzero_tag,"variables",len(var),"LP:",res.message)
    if res.success:
        for k in range(1+int(nonzero_tag)):
            print("  positive orbit totals",k,[(types[j],round(v,3)) for (l,j),v in zip(var,res.x)
                                                if l==k and v>1.e-6])
```

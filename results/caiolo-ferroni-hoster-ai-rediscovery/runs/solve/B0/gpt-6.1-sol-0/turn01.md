```python
import os, math, itertools, time
import numpy as np
import sympy as sp

UTIL = r'''
import math, itertools
import numpy as np
import sympy as sp
x=sp.Symbol("x")
def trim(a):
    while len(a)>1 and a[-1]==0: a.pop()
    return a
def addmul(a,b,c=1,shift=0):
    if len(a)<len(b)+shift: a.extend([0]*(len(b)+shift-len(a)))
    for i,v in enumerate(b): a[i+shift]+=c*v
    return a
def gamma(h):
    h=trim(list(h)); d=len(h)-1; rem=h[:]; g=[]
    for i in range(d//2+1):
        v=rem[i]; g.append(v)
        for j in range(d-2*i+1): rem[i+j]-=v*math.comb(d-2*i,j)
    assert not any(rem), ("not symmetric",h,rem)
    return trim(g)
def poly(a):
    return sp.Poly.from_list(list(reversed(a)),x)
def nonreal_candidate(h, tol=1e-7):
    g=gamma(h)
    if len(g)<=2: return False
    if len(g)==3: return g[1]**2 < 4*g[0]*g[2]
    scale=max(abs(v) for v in g)
    z=np.polynomial.polynomial.polyroots([v/scale for v in g])
    return max(abs(v.imag) for v in z)>tol
def certificate(h):
    p=poly(h)
    return p.count_roots(-sp.oo,sp.oo),p.degree()
def gaussian(n,k,q):
    if k<0 or k>n: return 0
    a=b=1
    for i in range(k): a*=q**(n-i)-1; b*=q**(i+1)-1
    return a//b
def rank_regular_h(counts):
    R=len(counts)-1
    F=[[1]]
    for d in range(1,R+1):
        v=[0]*(d+1)
        for j in range(d):
            for k in range(d-j+1):
                addmul(v,F[j],-(-1)**(d-j)*counts[d][j],k)
        F.append(trim(v))
    H=[0]*(R+1)
    for j in range(R+1):
        addmul(H,F[j],(-1)**(R-j)*counts[R][j],R-j)
    return trim(H)
def pg_trunc_h(d,r,q):
    C=[]
    for k in range(r):
        C.append([gaussian(k,j,q) for j in range(k+1)])
    C.append([gaussian(d,j,q) for j in range(r)]+[1])
    return rank_regular_h(C)
'''
with open("cfh_search_utils.py","w") as f:
    f.write(UTIL)
exec(UTIL)
t=time.time()
found=[]
tested=0
for q in [2,3,4,5,7,11,101]:
    for r in range(5,19):
        for d in range(r,r+5):
            h=pg_trunc_h(d,r,q)
            tested+=1
            if nonreal_candidate(h):
                cert=certificate(h)
                if cert[0]<cert[1]:
                    found.append((q,d,r,h,gamma(h),cert))
                    break
        if found: break
    if found: break
print("Projective geometries and truncations tested:",tested,
      "seconds",round(time.time()-t,2))
print("COUNTEREXAMPLE:",found[:1])
for r in [5,6,7]:
    h=pg_trunc_h(r,r,2)
    print("PG rank",r,"H =",h,"gamma =",gamma(h))
print("cwd",os.getcwd())
```

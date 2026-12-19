```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import itertools as it
import math
from collections import Counter
from fractions import Fraction as F
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Follow the near-equality 4-active-row vertex from samples 1101 and 350.
# U rows: (3,4,0)/5, (c,+s,0), (c,-s,0), (0,4,3)/5,
# (0,0,1), (-4,0,3)/5; c=(16-t^2)/(16+t^2), s=8t/(16+t^2).
# W=diag(1,t,t/2)/sqrt(1+5t^2/4). All six rows enter the full ray LP.
patterns = [(0,0,0,0,1,1),(0,0,1,1,1,1),(0,1,1,1,1,2),
            (1,1,1,1,1,1),(1,1,1,1,1,3),(1,1,1,1,2,2),(1,1,1,2,2,3)]
rr = set()
for h in patterns:
    for a in set(it.permutations(h)):
        nz = [i for i,x in enumerate(a) if x]
        for sg in it.product((-1,1),repeat=len(nz)-1):
            w = list(a)
            for i,s in zip(nz[1:],sg):
                w[i] *= s
            rr.add(tuple(w))
R = sorted(rr)
S = [(i,1,j,k,l,m) for i,j,k,l,m in it.product((-1,1),repeat=5)]
A = abs(np.array(S)@np.array(R).T)
assert A.shape==(32,3254)
idx = {h:i for i,h in enumerate(R)}
def rid(h):
    h = np.array(h)
    return idx[tuple(h*int(np.sign(h[np.flatnonzero(h)[0]])))]
e = np.eye(6,dtype=int)
pairs = [(i,j,rid(e[i]+e[j]),rid(e[i]-e[j])) for i,j in it.combinations(range(6),2)]
hub = e[0]+e[1]+e[2]
N = np.array([e[1]-e[2],e[0]-e[1],e[0]-e[2],hub+e[3],hub-e[3]]).T
J = [rid(h) for h in N.T]
cs = abs(np.array(S)@N).sum(axis=1)
assert np.all(cs==6)

def data(h):
    a,b,c,d,e,f = map(int,h)
    return (F(3*a-4*f,5)+b+c, F(4*(a+d),5), F(3*d+5*e+3*f,10), b+c,b-c)
dat = list(map(data,R))
# q0: fix the two axial rows positive, other signs independent with
# means equal to the axial coordinates. q0 is a dual optimum at t=0.
means = [F(3,5),1,1,0,0,F(-4,5)]
q0 = np.array([math.prod(F(1+s*x,2) for s,x in zip(row,means)) for row in S],object)
assert sum(q0)==1
d0 = q0@A
tight = [i for i,(x,y,z,m,n) in enumerate(dat) if d0[i]==abs(x)]
assert all(d0[i]>=abs(x) for i,(x,*_) in enumerate(dat))
assert [R[i] for i in tight if not dat[i][0]]==[tuple(e[1]-e[2])]
def quadratic(i):
    x,y,z,m,n = dat[i]
    if x==0:
        assert y==z==m==0
        return F(abs(n),2)
    return -F(m,8)*int(np.sign(x))+(y*y+z*z)/(2*abs(x))-F(5,8)*abs(x)

# Every primal maximizer at t=0 uses only tight rays, and saturates
# precisely the required sign rows q0>0 (other rows may also saturate).
# Finiteness of the vertex set makes the maximum quadratic coefficient
# on that face the exact second-order coefficient of the entire LP.
u = [quadratic(i) for i in tight]
T = A[:,tight]
pos = np.array(q0>0,bool)
res = linprog(-np.array(u,float), A_eq=T[pos],b_eq=np.ones(pos.sum()),
              A_ub=T[~pos],b_ub=np.ones((~pos).sum()),method="highs-ds")
dual = linprog(np.ones(32),A_ub=-T.T,b_ub=-np.array(u,float),
               bounds=[(None,None) if p else (0,None) for p in pos],method="highs-ds")
assert res.success and dual.success
def rat(v):
    return np.array([F(float(a)).limit_denominator(10**7) for a in v],object)
w,q1 = rat(res.x),rat(dual.x)
assert min(w)>=0 and min(q1[~pos])>=0
assert all(T[pos]@w==1) and max(T[~pos]@w)<=1
assert all(q1@T>=np.array(u,object))
ell = sum(q1)
assert sum(x*y for x,y in zip(w,u))==ell
ch = max((quadratic(a)+quadratic(b))/2 for i,j,a,b in pairs if {1,2}&{i,j})
na = sum(quadratic(i) for i in J)/6
assert ch<na<=ell<0
print("exact near-rank-one coefficients of t^2 in L, C, and projected N/6:",
      ell,ch,na,"; full LP face rays",len(tight),flush=True)
print("tangent-optimal primal [(h,lambda)]:",[(R[tight[i]],str(x)) for i,x in enumerate(w) if x])
print("tangent-optimal dual q1:",[str(x) for x in q1],flush=True)

# Turn the asymptotics into an all-ray certificate on a whole interval.
# Check polynomial domination by the first nonzero coefficient over
# 0<t<=tmax; no root finding or floating point in these comparisons.
def mul(p,q):
    out = [F(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            out[i+j] += x*y
    return out
def gap(i,c0,c1,c2):
    x,y,z,m,n = dat[i]
    p = [c0,c1,c2]
    out = mul(mul(p,p),[256,0,352,0,41,0,F(5,4)])
    for a in ([16*x,0,x-2*m],[0,16*y,8*n,y],[0,16*z,0,z]):
        for j,v in enumerate(mul(a,a)):
            out[j] -= v
    return out
def leading_test(poly,t):
    v = next((i for i,x in enumerate(poly) if x),None)
    if v is None:
        return True
    return poly[v]>0 and poly[v]+sum(min(F(0),x)*t**j
                                     for j,x in enumerate(poly[v+1:],1))>0

# Padding gives strict dual slack; the exact optimal coefficient ell
# above does not rely on this padding.
qpad = q1+F(1,32768)
assert sum(qpad)<0
dd = qpad@A
polys = [gap(i,d0[i],0,dd[i]) for i in range(len(R))]
eps = F(1,1000)
special = set(J)
for i,j,a,b in pairs:
    if {1,2}&{i,j}:
        special.update([a,b])
for i in special:
    v0,u2 = abs(dat[i][0]),quadratic(i)
    polys.append(gap(i,v0,0,u2+eps))
    polys.append([-x for x in gap(i,v0,0,u2-eps)])
assert na-ch>eps*F(11,6)
for k in range(5,32):
    tm = F(1,2**k)
    if min(q0+qpad*tm**2)<0:
        continue
    if not all(abs(dat[i][0])+(quadratic(i)+eps)*tm**2>=0 for i in special):
        continue
    # Pairs avoiding both near-axial settings have C_ij <= 4/5 + 2t.
    if F(4,5)+2*tm>=1+(ch-eps)*tm**2:
        continue
    if all(leading_test(p,tm) for p in polys):
        break
else:
    raise ArithmeticError("no certified interval")
print("exact interval 0<t<=",tm,": L <= 1 + (",sum(qpad),
      ")*t^2; L-C >= (",na-ch-eps*F(11,6),")*t^2;",
      len(polys),"polynomial checks",flush=True)

# Actual Frobenius norm (not its W projection) with Bob along W^T U^T h.
# For the difference of the two axial settings Bob is exactly e_y.
H = [sp.zeros(3) for _ in range(3)]
for col in N.T:
    x,y,z,m,n = data(col)
    z = 2*z
    X = [sp.Matrix([x,y,z]),sp.Matrix([0,F(n,2),0]),sp.Matrix([-F(m,8),0,0])]
    if not x:
        assert y==z==m==0 and n==2
        V = [sp.Matrix([0,1,0]),sp.zeros(3,1),sp.zeros(3,1)]
    else:
        sg = int(np.sign(x))
        V = [sp.Matrix([sg,0,0]),sp.Matrix([0,y/abs(x),z/(2*abs(x))]),
             sp.Matrix([-sg*(y*y+z*z/4)/(2*x*x),F(n,2)/abs(x),0])]
    for k in range(3):
        H[k] += sum((X[i]*V[k-i].T for i in range(k+1)),sp.zeros(3))/6
f2 = [sum(H[i].dot(H[k-i]) if H[i].is_Vector else
          sp.trace(H[i].T*H[k-i]) for i in range(k+1)) for k in []]
f2 = [sum(sp.trace(H[i].T*H[k-i]) for i in range(k+1)) for k in range(3)]
assert f2[0]==1 and f2[1]==0 and f2[2]<0
print("beta_C(N) scores",dict(Counter(map(int,cs))),
      "exact coefficients through degree two of ||U^T(N/6)V||_F^2:",f2)
```

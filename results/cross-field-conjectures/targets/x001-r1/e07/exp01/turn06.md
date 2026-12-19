```python
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import itertools as it
import math
from collections import Counter
from fractions import Fraction as F
import numpy as np
import sympy as sp
from scipy.optimize import linprog

types = [(0,0,0,0,1,1),(0,0,1,1,1,1),(0,1,1,1,1,2),
         (1,1,1,1,1,1),(1,1,1,1,1,3),(1,1,1,1,2,2),(1,1,1,2,2,3)]
rr = set()
for h in types:
    for a in set(it.permutations(h)):
        nz = [i for i,x in enumerate(a) if x]
        for sg in it.product((-1,1), repeat=len(nz)-1):
            v = list(a)
            for i,s in zip(nz[1:],sg):
                v[i] *= s
            rr.add(tuple(v))
R = sorted(rr)
S = [(i,1,j,k,l,m) for i,j,k,l,m in it.product((-1,1),repeat=5)]
A = abs(np.array(S)@np.array(R).T)
Ao = A.astype(object)
assert A.shape==(32,3254)
idx = {h:i for i,h in enumerate(R)}
def rid(h):
    s = next(int(np.sign(x)) for x in h if x)
    return idx[tuple(int(x)*s for x in h)]
e = np.eye(6,dtype=int)
pairs = [(i,j,rid(e[i]+e[j]),rid(e[i]-e[j])) for i,j in it.combinations(range(6),2)]
hub = e[0]+e[1]+e[2]
N = np.array([e[1]-e[2],e[0]-e[1],e[0]-e[2],hub+e[3],hub-e[3]]).T
J = [rid(h) for h in N.T]
scores = np.abs(np.array(S)@N).sum(axis=1)
assert set(scores)=={6}

# Alice: (3,4,0)/5, (c,s,0), (c,-s,0), (0,4,3)/5, (0,0,1),
# (-4,0,3)/5, with c=(16-t²)/(16+t²), s=8t/(16+t²).
# W proportional to diag(1,t,t/2), with unit Frobenius norm.
def data(h):
    a,b,c,d,e,f = map(int,h)
    return F(3*a-4*f,5)+b+c, F(4*(a+d),5), F(3*d+5*e+3*f,10), b+c,b-c
dat = list(map(data,R))
means = [F(3,5),1,1,0,0,F(-4,5)]
q0 = np.array([math.prod(F(1+s*x,2) for s,x in zip(row,means)) for row in S],object)
d0 = q0@Ao
tight = [i for i,(x,*_) in enumerate(dat) if d0[i]==abs(x)]
assert sum(q0)==1 and all(d0[i]>=abs(x) for i,(x,*_) in enumerate(dat))
assert [R[i] for i in tight if not dat[i][0]]==[tuple(e[1]-e[2])]
def quadratic(i):
    x,y,z,m,n = dat[i]
    if x==0:
        assert y==z==m==0
        return F(abs(n),2)
    return -F(m,8)*(1 if x>0 else -1)+(y*y+z*z)/(2*abs(x))-F(5,8)*abs(x)

u = np.array([quadratic(i) for i in tight],object)
T = A[:,tight]
To = T.astype(object)
pos = q0>0
res = linprog(-u.astype(float), A_eq=T[pos],b_eq=np.ones(pos.sum()),
              A_ub=T[~pos],b_ub=np.ones((~pos).sum()),method="highs-ds")
dual = linprog(np.ones(32),A_ub=-T.T,b_ub=-u.astype(float),
               bounds=[(None,None) if p else (0,None) for p in pos],
               method="highs-ds",options={"dual_feasibility_tolerance":1e-10,
                                          "primal_feasibility_tolerance":1e-10})
assert res.success and dual.success
def rat(x):
    return F(float(x)).limit_denominator(10**7)
w = np.array(list(map(rat,res.x)),object)
assert min(w)>=0 and all(To[pos]@w==1) and max(To[~pos]@w)<=1
ell_lo = w@u
act = np.flatnonzero(abs(dual.x)>1e-9)
slack = dual.x@T-u.astype(float)
order = np.argsort(abs(slack))
# Reconstruct the basic solution from integer equalities, not by
# separately rounding each rational, which can lose exact feasibility.
eq = [int(i) for i in order if abs(slack[i])<2e-7]
K = sp.Matrix(T[np.ix_(act,eq)])
piv = K.rref()[1]
q1 = np.array(list(map(rat,dual.x)),object)
if len(piv)==len(act):
    js = [eq[i] for i in piv]
    sol = sp.Matrix(T[np.ix_(act,js)]).T.inv()*sp.Matrix([u[i] for i in js])
    q1[:] = F(0)
    for i,x in zip(act,sol):
        q1[i] = F(int(x.p),int(x.q))
# An upward correction is itself an exact certificate if the numerical
# basis was not the optimal one. Each ray has positive total sign score.
corr = max([F(0)]+[-x for x in q1[~pos]]+
           [(u[j]-(q1@To)[j])/int(T[:,j].sum()) for j in range(len(u))])
q1 += corr
ell_hi = sum(q1)
assert min(q1[~pos])>=0 and all(q1@To>=u) and ell_lo<=ell_hi
na = sum(quadratic(i) for i in J)/6
ch = max((quadratic(a)+quadratic(b))/2 for i,j,a,b in pairs if {1,2}&{i,j})
assert ch<na<=ell_lo<=ell_hi<0
print("tangent LP: number of face rays",len(tight),"exact lower/upper",ell_lo,ell_hi,
      "uniform correction",corr,"N/6 coefficient",na,"best CHSH coefficient",ch,flush=True)
print("primal",[(R[tight[i]],str(x)) for i,x in enumerate(w) if x])
print("dual q1 in specified S order",[str(x) for x in q1],flush=True)

def mul(p,q):
    out = [F(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            out[i+j] += x*y
    return out
def gap(i,c0,c2):
    x,y,z,m,n = dat[i]
    p = [c0,0,c2]
    out = mul(mul(p,p),[256,0,352,0,41,0,F(5,4)])
    for a in ([16*x,0,x-2*m],[0,16*y,8*n,y],[0,16*z,0,z]):
        for j,v in enumerate(mul(a,a)):
            out[j] -= v
    return out
def leading_test(poly,t):
    v = next((i for i,x in enumerate(poly) if x),None)
    return v is None or (poly[v]>0 and
           poly[v]+sum(min(F(0),x)*t**j for j,x in enumerate(poly[v+1:],1))>0)

qpad = q1+F(1,32768)
assert sum(qpad)<0
dd = qpad@Ao
polys = [gap(i,d0[i],dd[i]) for i in range(len(R))]
eps = F(1,1000)
special = set(J)
for i,j,a,b in pairs:
    if {1,2}&{i,j}:
        special.update([a,b])
for i in special:
    v0,u2 = abs(dat[i][0]),quadratic(i)
    polys.append(gap(i,v0,u2+eps))
    polys.append([-x for x in gap(i,v0,u2-eps)])
adv = na-ch-eps*F(11,6)
assert adv>0
for k in range(5,41):
    tm = F(1,2**k)
    if min(q0+qpad*tm**2)<0:
        continue
    if not all(abs(dat[i][0])+(quadratic(i)+eps)*tm**2>=0 for i in special):
        continue
    if F(4,5)+2*tm>=1+(ch-eps)*tm**2:
        continue
    if all(leading_test(p,tm) for p in polys):
        break
else:
    raise ArithmeticError("no certified interval")
print("interval 0<t<=",tm,": L <= 1 + (",sum(qpad),")*t^2 and L-C >=",adv,"*t^2;",
      len(polys),"exact polynomial checks",flush=True)

H = [sp.zeros(3) for _ in range(3)]
for col in N.T:
    x,y,z,m,n = data(col)
    z = 2*z
    X = [sp.Matrix([x,y,z]),sp.Matrix([0,F(n,2),0]),sp.Matrix([-F(m,8),0,0])]
    if not x:
        assert y==z==m==0 and n==2
        V = [sp.Matrix([0,1,0]),sp.zeros(3,1),sp.zeros(3,1)]
    else:
        sg = 1 if x>0 else -1
        V = [sp.Matrix([sg,0,0]),sp.Matrix([0,y/abs(x),z/(2*abs(x))]),
             sp.Matrix([-sg*(y*y+z*z/4)/(2*x*x),F(n,2)/abs(x),0])]
    for k in range(3):
        H[k] += sum((X[i]*V[k-i].T for i in range(k+1)),sp.zeros(3))/6
f2 = [sum(sp.trace(H[i].T*H[k-i]) for i in range(k+1)) for k in range(3)]
assert f2[0]==1 and f2[1]==0 and f2[2]<0
print("classical scores of N",dict(Counter(map(int,scores))),
      "exact coefficients t^0,t^1,t^2 of actual normalized Frobenius norm squared",f2)
```

```python
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import itertools as it
import math
import time
from collections import Counter
from fractions import Fraction as F
import numpy as np
import sympy as sp
from scipy.linalg import solve_triangular
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

start = time.monotonic()
rng = np.random.default_rng(2460403)
S = np.array([(1,)+s for s in it.product((-1,1), repeat=5)], dtype=int)
patterns = [(0,0,0,0,1,1),(0,0,1,1,1,1),(0,1,1,1,1,2),
            (1,1,1,1,1,1),(1,1,1,1,1,3),(1,1,1,1,2,2),(1,1,1,2,2,3)]
rr = set()
for h in patterns:
    for a in set(it.permutations(h)):
        nz = np.flatnonzero(a)
        for t in it.product((-1,1), repeat=len(nz)-1):
            v = list(a)
            for i,sgn in zip(nz[1:],t):
                v[i] *= sgn
            rr.add(tuple(v))
R = np.array(sorted(rr), dtype=int)
assert R.shape == (3254,6)
A = abs(S @ R.T)
Ac = csc_matrix(A.astype(float))
phi = (1+sp.sqrt(5))/2
Z = sp.Matrix([list(np.roll(np.array([0,1,t*phi], dtype=object),j))
               for j in range(3) for t in (-1,1)])
Gex = (Z*Z.T/(1+phi**2)).applyfunc(sp.simplify)
B = np.array(((Gex-sp.eye(6))*sp.sqrt(5)).applyfunc(sp.simplify), dtype=int)
assert Gex == (sp.eye(6)+sp.Matrix(B)/sp.sqrt(5)).applyfunc(sp.simplify)
G0 = np.array(Gex,float)
U0 = np.array(Z,float)/math.sqrt(float(1+phi**2))

group = []
for p in it.permutations(range(6)):
    p = list(p)
    bp = B[np.ix_(p,p)]
    a = B[0]*bp[0]
    a[0] = 1
    if np.array_equal(a[:,None]*bp*a,B):
        group.append((p,a))
assert len(group)==60

def orbits(X):
    lookup = {tuple(x):i for i,x in enumerate(X)}
    seen,out = set(),[]
    for i,x in enumerate(X):
        if i not in seen:
            orb = set()
            for p,a in group:
                y = x[p]*a
                orb.add(lookup[tuple(y*np.sign(y[np.flatnonzero(y)[0]]))])
            assert not seen.intersection(orb)
            seen.update(orb)
            out.append(sorted(orb))
    return out

so,ro = orbits(S),orbits(R)
si,ri = [v[0] for v in so],[v[0] for v in ro]
K = sp.Matrix([[sp.Rational(int(A[i,v].sum()),len(v)) for v in ro] for i in si])
for i,orb in enumerate(so):
    for j,v in enumerate(ro):
        assert np.all(A[np.ix_(orb,v)].sum(axis=1)==int(K[i,j]*len(v)))
types = [(int(R[j]@R[j]),int(R[j]@B@R[j])) for j in ri]
b = [sp.sqrt((sp.Integer(a)+q/sp.sqrt(5))/3) for a,q in types]
bf = np.array([float(x) for x in b])
def lp(obj,mat):
    ans = linprog(-obj,A_ub=mat,b_ub=np.ones(mat.shape[0]),method="highs-ds")
    if not ans.success:
        raise RuntimeError(ans.message)
    return ans
res = lp(bf,np.array(K,float))
pr = [j for j,x in enumerate(res.x) if x>1e-8]
lam = sp.Matrix([sp.Rational(F(float(res.x[j])).limit_denominator(10**6)) for j in pr])
sc = K[:,pr]*lam
assert all(0<=x<=1 for x in sc) and max(sc)==1
act = np.flatnonzero(-res.ineqlin.marginals>1e-8).tolist()
choices = pr+[j for j in range(len(ro)) if j not in pr and abs(res.lower.marginals[j])<1e-8]
basis = []
for j in choices:
    if K.extract(act,basis+[j]).rank()>len(basis):
        basis.append(j)
    if len(basis)==len(act):
        break
assert len(basis)==len(act)
V = K.extract(act,basis).T.inv()
yy = V*sp.Matrix([b[j] for j in basis])
L = sum(w*b[j] for j,w in zip(pr,lam))
C = sp.sqrt((1+2/sp.sqrt(5))/3)

P = 1<<100
def sqrt_interval(a):
    t = math.isqrt(a.numerator*P*P//a.denominator)
    return F(t,P),F(t+1,P)
r0,r1 = sqrt_interval(F(5))
bounds = []
for a,q in types:
    v0,v1 = sorted((F(q)/r0,F(q)/r1))
    bounds.append((sqrt_interval((a+v0)/3)[0],sqrt_interval((a+v1)/3)[1]))

def cert_nonneg(terms):
    c = Counter()
    for j,w in terms:
        c[j] += F(w)
    lo = sum(w*bounds[j][int(w<0)] for j,w in c.items())
    if lo>0:
        return "positive"
    expr = sum(sp.Rational(w)*b[j] for j,w in c.items() if w)
    if sp.simplify(expr)==0:
        return "zero"
    raise ArithmeticError(("unresolved radical comparison",expr))

checks = []
for i in range(len(act)):
    checks.append(cert_nonneg(zip(basis,V[i,:])))
for j in range(len(ro)):
    coef = K.extract(act,[j]).T*V
    checks.append(cert_nonneg(list(zip(basis,coef))+[(j,-1)]))
for sign in (-1,1):
    checks.append(cert_nonneg(list(zip(pr,sign*lam))+
                              list(zip(basis,-sign*sp.ones(1,len(act))*V))))
Llo = sum(F(w)*bounds[j][0] for j,w in zip(pr,lam))
Lhi = sum(F(w)*bounds[j][1] for j,w in zip(pr,lam))
Chi = sqrt_interval((1+F(2)/r0)/3)[1]
assert Chi<Llo<=Lhi<1

# For the orbit-averaged primal, H is exactly scalar. Verify its
# second-moment identity on each used orbit before reporting ||H||^2.
for j in pr:
    h = R[ro[j]]
    Q = sp.Matrix(h.T@h)
    a,q = types[j]
    diff = Gex*Q*Gex - len(h)*(sp.Integer(a)+q/sp.sqrt(5))*Gex/3
    assert diff.applyfunc(sp.simplify)==sp.zeros(6)
print("exact icosahedron, W=I/sqrt(3); sign/ray orbit counts:",len(so),len(ro))
print("primal (h,orbit size,total weight):",
      [(R[ri[j]].tolist(),len(ro[j]),str(w)) for j,w in zip(pr,lam)])
print("dual (s,orbit size,total mass):",
      [(S[si[i]].tolist(),len(so[i]),str(sp.simplify(w))) for i,w in zip(act,yy)])
print("exact K/primal-dual checks:",dict(Counter(checks)),
      "32 classical scores:",dict(Counter(str(x) for x,v in zip(sc,so) for _ in v)))
print("L =",sp.simplify(L),"C =",C,"||H||^2 =",sp.simplify(L**2),
      "L-C >",int((Llo-Chi)*10**12),"/10^12",flush=True)

# Full LP (not the symmetry quotient): retain distinct basic matrices
# selected by tie perturbations and check their classical norms exactly.
bfull = np.linalg.norm(R@U0,axis=1)/math.sqrt(3)
verts = {}
for k in range(48):
    eps = (0,1e-6,1e-4,.004,.02,.05)[k%6] if k<6 else (1e-6,1e-4,.004,.02,.05)[k%5]
    ans = lp(bfull*(1+eps*rng.uniform(-1,1,len(R))),Ac)
    J = np.flatnonzero(ans.x>1e-8)
    ws = [F(float(ans.x[j])).limit_denominator(10**6) for j in J]
    den = math.lcm(*(w.denominator for w in ws))
    iw = [int(w*den) for w in ws]
    scores = A[:,J].astype(object) @ np.array(iw,dtype=object)
    assert max(scores)==den and min(iw)>0
    tight = A[np.ix_(np.flatnonzero(scores==den),J)]
    if np.linalg.matrix_rank(tight)!=len(J):
        assert sp.Matrix(tight).rank()==len(J)
    key = tuple(zip(map(int,J),ws))
    verts[key] = (R[J].T*np.array(iw),den)
print("icosahedral full LP vertices:",len(verts),
      "support sizes:",dict(Counter(len(k) for k in verts)),flush=True)

# Unrestricted elliptope SDP. A sign optimum is recognized by a dual
# PSD test. Otherwise follow the dual log-det central path; normalize
# the primal Gram and record the actual upper-minus-lower SDP residual.
def gram_sdp(Q):
    n = len(Q)
    Q = (Q+Q.T)/2
    scale = np.linalg.norm(Q,2)
    if scale==0:
        return np.eye(n),0.
    Q = Q/scale
    _,u = np.linalg.eigh(Q)
    s = np.where(u[:,-1]>=0,1.,-1.)
    for _ in range(3):
        for i in range(n):
            if s[i]*(Q[i]@s-Q[i,i]*s[i])<0:
                s[i] *= -1
    v = s*(Q@s)
    mineig = np.linalg.eigvalsh(np.diag(v)-Q)[0]
    if mineig>=-1e-12:
        return np.outer(s,s),n*max(0.,-mineig)*scale
    I = np.eye(n)
    y = np.sum(abs(Q),axis=1)+1
    for mu in (0.25,0.05,0.01,0.002,4e-4,8e-5,1.6e-5,3.2e-6,6.4e-7,1.28e-7,2.56e-8):
        for _ in range(45):
            l = np.linalg.cholesky(np.diag(y)-Q)
            li = solve_triangular(l,I,lower=True,check_finite=False)
            inv = li.T@li
            grad = 1-mu*np.diag(inv)
            if np.linalg.norm(grad,np.inf)<2e-7:
                break
            dy = np.linalg.solve(mu*(inv**2),-grad)
            slope = grad@dy
            if -slope<1e-17*mu:
                break
            eig = np.linalg.eigvalsh((li*dy)@li.T)
            step = min(1.,-.97/eig[0]) if eig[0]<0 else 1.
            for _ in range(50):
                if step*dy.sum()-mu*np.log1p(step*eig).sum()<=.05*step*slope:
                    break
                step *= .5
            y += step*dy
    l = np.linalg.cholesky(np.diag(y)-Q)
    li = solve_triangular(l,I,lower=True,check_finite=False)
    X = li.T@li
    a = np.sqrt(np.diag(X))
    X = X/a[:,None]/a
    residual = (y.sum()-np.sum(Q*X))*scale
    return X,max(0.,residual)

def rational_unit_rows(G,K=10**8):
    e,v = np.linalg.eigh((G+G.T)/2)
    rows = v*np.sqrt(np.maximum(0,e))
    rows /= np.linalg.norm(rows,axis=1,keepdims=True)
    ans = []
    for x in rows:
        sg = 1 if x[-1]>=0 else -1
        x = sg*x
        p = [int(round(K*t/(1+x[-1]))) for t in x[:-1]]
        p2 = sum(t*t for t in p)
        den = K*K+p2
        a = [sg*2*K*t for t in p]+[sg*(K*K-p2)]
        assert sum(t*t for t in a)==den**2
        ans.append([sp.Rational(t,den) for t in a])
    return sp.Matrix(ans)

best = -1.
residual = 0.
finished = 0
sign_end = 0
violation = False
for key,(N,den) in verts.items():
    M = N.astype(float)/den
    local = -1.
    for seed in range(3):
        if seed==0:
            GA = G0.copy()
        else:
            U = rng.normal(size=(6,seed+1))
            U /= np.linalg.norm(U,axis=1,keepdims=True)
            GA = U@U.T if seed==1 else .6*G0+.4*(U@U.T)
        old = -1.
        for rep in range(18):
            GB,rb = gram_sdp(M.T@GA@M)
            GA,ra = gram_sdp(M@GB@M.T)
            residual = max(residual,ra,rb)
            val = float(np.sum(GA*(M@GB@M.T)))
            local = max(local,val)
            if val>1+1e-10:
                Uq,Vq = rational_unit_rows(GA),rational_unit_rows(GB)
                H = Uq.T*sp.Matrix(N)*Vq
                fro2 = sum(t*t for t in H)
                cs = abs(S@N).sum(axis=1)
                if fro2>int(max(cs))**2:
                    print("EXACT COUNTEREXAMPLE: N =",N.tolist(),"U =",Uq.tolist(),
                          "V =",Vq.tolist(),"scores =",cs.tolist(),"Frob^2 =",fro2,flush=True)
                    violation = True
                    break
            if abs(val-old)<1e-9:
                break
            old = val
        if violation:
            break
    best = max(best,local)
    sign_end += int(abs(local-1)<1e-8)
    finished += 1
    if violation or time.monotonic()-start>235:
        break
print("unrestricted alternating Gram SDPs, 3 starts: vertices finished",finished,
      "best squared ratio",best,"vertices reaching 1 to 1e-8",sign_end,
      "max one-SDP numerical primal-dual gap",residual,"strict exact violation",violation,
      flush=True)
```

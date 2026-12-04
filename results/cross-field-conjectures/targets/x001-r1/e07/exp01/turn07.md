```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import itertools as it
import math
import time
from collections import Counter
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

# First extend the exact icosahedral result to an open set. All square
# roots below are enclosed by integer square roots, not floating point.
P = 1 << 100
def sqrt_bounds(x):
    x = F(x)
    n = math.isqrt(x.numerator*P**2//x.denominator)
    return F(n,P), F(n+1,P)

rlo,rhi = sqrt_bounds(5)
Llo = (sqrt_bounds(6*rlo+18)[0] + sqrt_bounds(150-30*rhi)[0]
       + sqrt_bounds(30*rlo+75)[0])/33
Lhi = (sqrt_bounds(6*rhi+18)[1] + sqrt_bounds(150-30*rlo)[1]
       + sqrt_bounds(30*rhi+75)[1])/33
klo,khi = Llo/sqrt_bounds(3)[1], Lhi/sqrt_bounds(3)[0]
r,eps = F(26,25),F(1,2048)
abhi = sqrt_bounds(1+2/rlo)[1]  # a+b, a,b=sqrt((1 +/- 1/sqrt(5))/2)
blo = sqrt_bounds((1-1/rlo)/2)[0]
assert khi < blo and r < (1+rlo)/2  # b>k, a/b=phi>r

# Let sigma_1 >= sigma_2 >= sigma_3 and sigma_1/sigma_3 <= r.
# The orbit witness H=(L0/sqrt(3))*I yields L >= k*sum(sigma_i)
# at the ideal rows, by choosing Bob's common rotation from the polar
# decomposition. Moving every Alice row by <= eps costs this witness
# at most eps*sigma_1*sum_h lambda_h*||h||_1.
wcost = 2*F(5,11) + 4*F(5,22) + 6*F(1,11)
assert wcost == F(26,11)
# For an ideal pair, write its score a*x+b*y using orthonormal sum and
# difference directions. Tangents to sqrt at sigma_1^2 and sigma_2^2
# give a*x+b*y <= a*sigma_1+b*sigma_2: x^2<=sigma_1^2,
# x^2+y^2<=sigma_1^2+sigma_2^2, and a/sigma_1>=b/sigma_2.
# Moving the two rows increases this upper bound by <=2*eps*sigma_1.
gaplo = (klo*(2*r+1)-r*(abhi+(wcost+2)*eps))/sqrt_bounds(1+2*r*r)[1]
# For every beta_C<=1 feasible lambda, sum lambda*|h_i|<=1:
# average |s.h| over uniform signs conditional on s_i, then use Jensen.
# Hence the total perturbation cost for any vertex is <=6*eps*sigma_1.
# At ideal rows, monotonicity in WW^T gives L <= sqrt(3)*L0*sigma_1.
Lupper = (sqrt_bounds(3)[1]*Lhi+6*eps)*r/sqrt_bounds(2+r*r)[0]
assert gaplo>F(1,2000) and Lupper<F(5,6)
print("Whole icosahedral neighborhood, max row distance",eps,
      "and max/min singular value <=",r,": L-C >",
      int(gaplo*10**9),"/10^9; L <",math.ceil(Lupper*10**9),"/10^9",flush=True)

# Classify individual samples exactly, including putative L=C cases.
start = time.monotonic()
rng = np.random.default_rng(2460401)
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
R = np.array(sorted(rr),dtype=np.int64)
S = np.array([(1,)+s for s in it.product((-1,1),repeat=5)],dtype=np.int64)
A = abs(S@R.T)
assert A.shape==(32,3254)
Ac = csc_matrix(A.astype(float))
AT = np.ascontiguousarray(A.T,dtype=float)
idx = {tuple(h):i for i,h in enumerate(R)}
E = np.eye(6,dtype=int)
pairs = np.array([(idx[tuple(E[i]+E[j])],idx[tuple(E[i]-E[j])])
                  for i,j in it.combinations(range(6),2)])

def unit(x):
    return x/np.linalg.norm(x,axis=-1,keepdims=True)
def frame():
    return np.linalg.qr(rng.normal(size=(3,3)))[0]
def instance(k):
    family = k%5
    mode = (k//5)%6
    t = int(rng.integers(8,95))
    spectra = [np.sort(rng.integers(10,101,3))[::-1],
               [100,rng.integers(35,101),rng.integers(1,12)],
               rng.integers(90,111,3),[100,t,max(1,t+rng.integers(-4,5))],
               [200,rng.integers(2,31),rng.integers(1,21)],
               [37]*3 if (k//30)%2==0 else rng.integers(3,201,3)]
    d = np.array(spectra[mode],dtype=np.int64)
    d //= math.gcd(*d)
    ep = 10**rng.uniform(-2.8,-0.45)
    if family<3:
        u = []
        for j in range(3):
            th = rng.uniform(0,np.pi)
            if family==0:
                Q = np.eye(3)[:,:2]
            elif family==1:
                az = j*np.pi/3+rng.uniform(-.15,.15)
                Q = np.array([[1.,0.],[0.,np.cos(az)],[0.,np.sin(az)]])
            else:
                Q = frame()[:,:2]
            f,g = (Q@[[np.cos(th),-np.sin(th)],[np.sin(th),np.cos(th)]]).T
            a,b = np.linalg.norm(d*f),np.linalg.norm(d*g)
            u.extend([unit(a*f+b*g),unit(a*f-b*g)])
        u = np.array(u)+ep*rng.normal(size=(6,3))
    elif family==3:
        phi = (1+np.sqrt(5))/2
        u = np.array([np.roll([0.,1.,t*phi],j) for j in range(3) for t in (-1,1)])
        u = unit(u)@frame()+ep*rng.normal(size=(6,3))
    else:
        u = rng.normal(size=(6,3))
    K = int(rng.choice([64,128,256,512]))
    x = unit(u)
    x *= np.where(x[:,2:]>=0,1,-1)
    p,q = np.rint(K*x[:,:2]/(1+x[:,2:])).astype(np.int64).T
    g = np.column_stack((2*K*p,2*K*q,K*K-p*p-q*q,K*K+p*p+q*q))
    g //= np.gcd.reduce(abs(g),axis=1)[:,None]
    assert np.array_equal((g[:,:3]**2).sum(axis=1),g[:,3]**2)
    if k%3==0:
        rng.uniform(-1,1,len(R))
    return g,d

def bsquares(g,d):
    l = math.lcm(*map(int,g[:,3]))
    X = np.array([[int(a)*int(j)*(l//int(row[3])) for a,j in zip(row,d)]
                  for row in g],dtype=object)
    return ((R@X)**2).sum(axis=1),l*l*int(d@d)

Qden = 1 << 46
def apportion(q):
    q = np.maximum(0,q)
    if not q.sum():
        q = np.ones(len(q))
    v = q*(Qden/q.sum())
    n = np.floor(v).astype(np.int64)
    rem = Qden-int(n.sum())
    assert 0<=rem<=len(n)
    n[np.argsort(n-v)[:rem]] += 1
    assert min(n)>=0 and n.sum()==Qden
    return n

def certify_pair(q,blocks,a,b,B):
    wa,wb = [apportion(q[ss])@A[ss] for ss in blocks]
    wa,wb = wa.astype(object),wb.astype(object)
    # Desired: wa sqrt(Ba) + wb sqrt(Bb) >= 2 Qden sqrt(Bh).
    va,vb = wa*wa*B[a], wb*wb*B[b]
    h = (4*Qden**2)*B-va-vb
    mask = h>0
    return bool(np.all(h[mask]**2 <= 4*va[mask]*vb[mask]))

def pair_dual(b,B,a,c):
    blocks = [A[:,a]==2,A[:,c]==2]
    assert np.all(blocks[0]!=blocks[1])
    eq = np.zeros((2,33))
    eq[:,:32] = blocks
    other = np.ones(len(R),bool)
    other[[a,c]] = False
    active = np.setdiff1d(pairs.ravel(),[a,c])
    rhs = [b[a]/2,b[c]/2]
    for rep in range(23):
        if rep==22:
            active = np.flatnonzero(other)
        t = np.column_stack((-AT[active],np.ones(len(active))))
        sol = linprog(np.r_[np.zeros(32),-1.],A_ub=t,b_ub=-b[active],
                      A_eq=eq,b_eq=rhs,bounds=[(0,None)]*32+[(None,1.)],
                      method="highs-ds",options={"primal_feasibility_tolerance":1e-9,
                                                 "dual_feasibility_tolerance":1e-9})
        if not sol.success:
            return False
        q = sol.x[:32]
        if sol.x[-1]<-1e-8:
            return False
        sl = AT@q-b
        sl[~other] = np.inf
        if sl.min()>=-2e-9 and certify_pair(q,blocks,a,c,B):
            return True
        sl[active] = np.inf
        add = np.argsort(sl)[:24]
        if not np.isfinite(sl[add[0]]):
            break
        active = np.unique(np.r_[active,add[np.isfinite(sl[add])]])
    return False

def verify_strict(b,B,D):
    sol = linprog(-b,A_ub=Ac,b_ub=np.ones(32),method="highs-ds")
    if not sol.success:
        raise RuntimeError(sol.message)
    J = np.flatnonzero(sol.x>1e-8)
    ws = [F(float(sol.x[i])).limit_denominator(10**6) for i in J]
    den = math.lcm(*(x.denominator for x in ws))
    iw = np.array([int(x*den) for x in ws],dtype=object)
    assert min(iw)>0 and max(A[:,J].astype(object)@iw)<=den
    inds = np.unique(np.r_[J,pairs.ravel()])
    lo = {i:math.isqrt(int(B[i])*P**2//D) for i in inds}
    return (F(sum(int(w)*lo[i] for i,w in zip(J,iw)),den*P)
            -F(max(lo[i]+lo[j]+2 for i,j in pairs),2*P))

cases = Counter()
unknown = []
for k in range(1500):
    g,d = instance(k)
    b = np.linalg.norm((R@(g[:,:3]/g[:,3:]))*d,axis=1)/np.linalg.norm(d)
    a,c = pairs[np.argmax(b[pairs].sum(axis=1))]
    B,den = bsquares(g,d)
    if pair_dual(b,B,a,c):
        cases[k%5,"L=C"] += 1
    elif verify_strict(b,B,den)>0:
        cases[k%5,"L>C"] += 1
    else:
        cases[k%5,"unresolved"] += 1
        unknown.append(k)
    if time.monotonic()-start>252:
        break
print("exact classification (family, conclusion):",dict(sorted(cases.items())),
      "unresolved indices:",unknown,"samples completed:",sum(cases.values()),
      "seconds:",round(time.monotonic()-start,1),flush=True)
```

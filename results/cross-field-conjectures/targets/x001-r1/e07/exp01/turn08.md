```python
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import itertools as it
import math
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Resolve the eight outstanding L versus C comparisons. Reconstruct the
# dual in the span of exact square roots rather than rounding its masses.
targets = {200,290,770,771,950,1010,1310,1420}
rng = np.random.default_rng(2460401)
chooser = np.random.default_rng(2460408)
types = [(0,0,0,0,1,1),(0,0,1,1,1,1),(0,1,1,1,1,2),
         (1,1,1,1,1,1),(1,1,1,1,1,3),(1,1,1,1,2,2),(1,1,1,2,2,3)]
rr = set()
for h in types:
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
Ao = A.astype(object)
idx = {tuple(h):i for i,h in enumerate(R)}
E = np.eye(6,dtype=int)
pairs = np.array([(idx[tuple(E[i]+E[j])],idx[tuple(E[i]-E[j])])
                  for i,j in it.combinations(range(6),2)])

def unit(x):
    return x/np.linalg.norm(x,axis=-1,keepdims=True)
def frame():
    return np.linalg.qr(rng.normal(size=(3,3)))[0]
def instance(k):
    family,mode = k%5,(k//5)%6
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
    if k%3==0:
        rng.uniform(-1,1,len(R))
    return g,d

def select_basis(pos,order):
    basis,ids = {},[]
    for j in order:
        x = A[pos,j].copy()%1009
        for p,row in basis.items():
            x = (x-x[p]*row)%1009
        nz = np.flatnonzero(x)
        if len(nz):
            p = int(nz[0])
            basis[p] = x*pow(int(x[p]),-1,1009)%1009
            ids.append(int(j))
            if len(ids)==len(pos):
                return ids
    return None

def exact_zero(terms):
    groups = {}
    for value,coeff in terms:
        value,coeff = int(value),int(coeff)
        if not value or not coeff:
            continue
        for rep in groups:
            rt = math.isqrt(value*rep)
            if rt*rt==value*rep:
                groups[rep] += Fraction(coeff*rt,rep)
                break
        else:
            groups[value] = Fraction(coeff)
    return not any(groups.values())

def certify(pos,base,ab,B,lo,err):
    # q = Y @ b[base]/den. For a common positive normalization,
    # 2^128 sqrt(B_j) belongs to [lo_j,lo_j+err_j].
    inv = sp.Matrix(A[np.ix_(pos,base)].T).inv()
    den = math.lcm(*(int(x.q) for x in inv))
    Y = np.zeros((32,len(base)),dtype=object)
    Y[pos,:] = np.array((den*inv).tolist(),dtype=object).astype(object)
    Y = np.array([[int(t) for t in row] for row in Y],dtype=object)
    rb = B[base]
    mid = Y@lo[base]
    qlo = mid+np.minimum(Y,0)@err[base]
    qhi = mid+np.maximum(Y,0)@err[base]
    if min(qhi)<0:
        return None
    for i in np.flatnonzero(qlo<0):
        if not exact_zero(zip(rb,Y[i])):
            return None
    slacklo = qlo@Ao-den*(lo+err)
    slackhi = qhi@Ao-den*lo
    if min(slackhi)<0:
        return None
    for j in np.flatnonzero(slacklo<0):
        if not exact_zero(list(zip(rb,Ao[:,j]@Y))+[(B[j],-den)]):
            return None
    for j in ab:
        if not exact_zero(list(zip(rb,Ao[:,j]@Y))+[(B[j],-den)]):
            return None
    # The two pair columns sum to 2 on every sign row. Their exact
    # saturation proves sum(q)=(b_plus+b_minus)/2, hence L=C.
    assert np.all(A[:,ab].sum(axis=1)==2)
    return len(pos),len(np.flatnonzero(slacklo<0)),den

def compare(g,d):
    l = math.lcm(*map(int,g[:,3]))
    X = np.array([[int(a)*int(v)*(l//int(row[3])) for a,v in zip(row,d)]
                  for row in g],dtype=object)
    B = ((R@X)**2).sum(axis=1)
    lo = np.array([math.isqrt(int(x)<<256) for x in B],dtype=object)
    err = np.array([int(t*t!=(int(x)<<256)) for t,x in zip(lo,B)],dtype=object)
    b = np.linalg.norm((R@(g[:,:3]/g[:,3:]))*d,axis=1)/np.linalg.norm(d)
    ab = pairs[np.argmax(b[pairs].sum(axis=1))]
    allowed = np.ones(32,bool)
    dup = []
    for i,j in it.combinations(range(6),2):
        for sg in (-1,1):
            if np.array_equal(g[i,:3]*g[j,3],sg*g[j,:3]*g[i,3]):
                allowed &= S[:,i]==sg*S[:,j]
                dup.append((i,j,sg))
    seen = set()
    for trial in range(20):
        ss = np.flatnonzero(allowed if trial%4!=3 else np.ones(32,bool))
        T = A[ss].T.astype(float)
        obj = np.ones(len(ss)) if trial==0 else chooser.normal(size=len(ss))
        ans = linprog(obj,A_ub=-T,b_ub=-b,A_eq=T[ab],b_eq=b[ab],
                      method="highs-ds",options={"primal_feasibility_tolerance":1e-10,
                                                 "dual_feasibility_tolerance":1e-10})
        if not ans.success:
            continue
        sl = abs(T@ans.x-b)
        for tol in (1e-12,1e-10,1e-9):
            pos = ss[ans.x>tol]
            for perturb in (0.,1e-13,1e-10):
                order = np.argsort(sl+perturb*chooser.uniform(size=len(b)))
                order = np.r_[ab,order[sl[order]<1e-7]]
                base = select_basis(pos,order)
                if base is None:
                    continue
                key = (tuple(pos),tuple(sorted(base)))
                if key in seen:
                    continue
                seen.add(key)
                out = certify(pos,base,ab,B,lo,err)
                if out is not None:
                    return ("L=C",dup,ab.tolist(),out,pos.tolist(),base)
    return ("unresolved",dup,len(seen))

counts = {}
for k in range(max(targets)+1):
    g,d = instance(k)
    if k in targets:
        out = compare(g,d)
        counts[out[0]] = counts.get(out[0],0)+1
        print("sample",k,out,flush=True)
print("new exact classifications:",counts,flush=True)
```

```python
from itertools import product, combinations, islice
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Strengthen the order-seven test: require the SAME nonnegative inverse,
# two-sided certificates for every batch, and check every proper induced
# restriction of all eight variants, recomputing distances before omissions.
n = 7
u = np.arange(3)
v = u+3
s,p = (u+1)%3,(u-1)%3
spec = np.array(list(product(range(2),range(3),range(3),range(3))))
subs = [np.array(S) for k in range(1,n) for S in combinations(range(n),k)]
binary = {k:np.array([a for a in product(range(2),repeat=k) if any(a)])
          for k in range(1,n+1)}
stats = Counter()
best = {}

def signed(F):
    return F-((F@F>0)&(F==0)&~np.eye(F.shape[-1],dtype=bool)).astype(int)

def cert(A):
    k = len(A)
    hit = np.flatnonzero(np.max(binary[k]@A,axis=1)<=0)
    if len(hit): return True,binary[k][hit[0]]
    r = linprog(np.zeros(k),A_ub=A.T,b_ub=np.zeros(k),A_eq=np.ones((1,k)),
                b_eq=[1],bounds=(0,None),method="highs")
    dual = r.success
    if not dual:
        assert r.status==2
        r = linprog(np.ones(k),A_ub=-A,b_ub=-np.ones(k),bounds=(1,None),method="highs")
        assert r.success
    f = [Fraction(float(t)).limit_denominator(10000) for t in r.x]
    d = lcm(*(x.denominator for x in f))
    x = np.array([int(t*d) for t in f],dtype=object)
    if dual: assert min(x)>=0 and max(x)>0 and max(x@A)<=0
    else: assert min(x)>0 and min(A@x)>0
    return dual,x

def test(block):
    codes = np.array(block)
    F = np.zeros((len(block),n,n),dtype=int)
    F[:,u,u[s]] = F[:,v,v[s]] = 1
    for i in u:
        t = spec[codes[:,i]]
        F[:,v[s[i]],u[i]] = t[:,0]
        F[:,u[i],v[p[i]]],F[:,v[p[i]],u[i]] = t[:,1]==1,t[:,1]==2
        F[:,u[i],6],F[:,6,u[i]] = t[:,2]==1,t[:,2]==2
        F[:,v[i],6],F[:,6,v[i]] = t[:,3]==1,t[:,3]==2
    R = F+F@F>0
    good = np.ones(len(F),dtype=bool)
    for i in u:
        K = (F[:,v[i]]>0)&~R[:,u[i]]
        L = (F[:,:,u[i]]>0)&~R[:,:,v[i]]
        good &= K[:,v[s[i]]]&L[:,u[p[i]]]&(K.sum(1)==1)&(L.sum(1)==1)
    F,R,codes = F[good],R[good],codes[good]
    if not len(F): return
    M = signed(F)
    allowed = M==-1
    allowed[:,u,v] = False
    Js = []
    for mask in range(8):
        h = np.array([mask>>int(i)&1 for i in u])
        J = F.copy()
        J[:,u,v] += h
        Js.append(J)
        D = np.zeros_like(F)
        D[:,u,v] = h*(1+R[:,u,v].astype(int))
        D[:,u,v[s]] = -np.maximum(h,h[s])
        assert np.array_equal(signed(J),M+D)
        for S in subs:
            if len(S)<3: continue
            X = J[:,S[:,None],S]
            ii = np.flatnonzero(np.all(X.sum(1)==1,axis=1)&np.all(X.sum(2)==1,axis=1))
            if len(ii):
                g,a,b = np.where((X[ii]@X[ii])>0)
                allowed[ii[g],S[a],S[b]] = False
    Amax = M+allowed
    ok = np.ones(len(F),dtype=bool)
    for A in [Amax,Amax.transpose(0,2,1)]:
        ok &= ~np.any(np.max(binary[n]@A,axis=2)<=0,axis=1)
    for z in np.flatnonzero(ok):
        if any(cert(t)[0] for t in (Amax[z],Amax[z].T)): continue
        cells = list(zip(*np.where(allowed[z])))
        for size in range(1,len(cells)+1):
            for omit in combinations(cells,size):
                O = np.zeros((n,n),dtype=int)
                for a,b in omit: O[a,b] = 1
                A = M[z]+O
                if any(cert(t)[0] for t in (A,A.T)): continue
                Ns = [signed(J[z])+O for J in Js]
                certs = []
                for N in Ns[1:]:
                    d,y = cert(N)
                    if not d: break
                    d,x = cert(N.T)
                    if not d: break
                    certs.append((y.tolist(),x.tolist()))
                if len(certs)<7: continue
                stats["all seven blocked on both sides"] += 1
                Ap = sp.Matrix(A)
                if not Ap.det(): continue
                B = Ap.inv()
                if min(B)<0: continue
                stats["also inverse-nonnegative"] += 1
                for mask,(y,x) in enumerate(certs,1):
                    N = sp.Matrix(Ns[mask])
                    assert max(sp.Matrix([y])*N*B)<=0 and max(B*N*sp.Matrix(x))<=0
                bad = []
                for mask,J in enumerate(Js):
                    for S in subs:
                        ix = np.ix_(S,S)
                        N = signed(J[z][ix])
                        N += O[ix]*(N==-1)
                        for side,t in enumerate((N,N.T)):
                            d,w = cert(t)
                            if not d:
                                bad.append((mask,S.tolist(),side,w.tolist()))
                stats["failed proper (mask,support,side) tests: "+str(len(bad))] += 1
                if not best or (len(bad),size)<(best["failures"],len(best["omissions"])):
                    best.update(failures=len(bad),first_failure=next(iter(bad),None),
                                arcs=np.argwhere(F[z]).tolist(),gains=(1+R[z,u,v].astype(int)).tolist(),
                                omissions=[(int(a),int(b)) for a,b in omit],det=int(Ap.det()),
                                B=B.tolist(),certs=certs,code=codes[z].tolist())
orbits = (t for t in product(range(len(spec)),repeat=3)
          if t<=t[1:]+t[:1] and t<=t[2:]+t[:2])
while batch := list(islice(orbits,512)):
    test(batch)
print(dict(stats))
print("best relaxed example, NOT a graph counterexample:",best)
```

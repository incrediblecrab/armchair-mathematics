```python
from itertools import product, combinations, islice
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Exhaust *continuous* single-second weakenings on seven vertices.
# For A(t)=A+t e_a e_b', a dual at t=1 works throughout [0,1].
# Otherwise A(1) is strict, so every dual at any t must have y_a>0.
# Normalize y_a=1. The last non-strict t is the LP
#   max t : y>=0, y_a=1, y'A+t e_b'<=0.
# Certify its optimum exactly by w>=0, w_b=1, Aw+t e_a>=0.
# Pairing w with any normalized dual bounds its feasible parameter by t.
n = 7
u = np.arange(3)
v = u+3
s,p = (u+1)%3,(u-1)%3
spec = np.array(list(product(range(2),range(3),range(3),range(3))))
subs = [np.array(S) for k in range(1,n) for S in combinations(range(n),k)]
binary = {k:np.array([a for a in product(range(2),repeat=k) if any(a)])
          for k in range(1,n+1)}
stats = Counter()
first = {}

def signed(F):
    return F-((F@F>0)&(F==0)&~np.eye(F.shape[-1],dtype=bool)).astype(int)

def ratvector(x):
    return np.array([Q(float(i)).limit_denominator(100000) for i in x],dtype=object)

def has_dual(A):
    k = len(A)
    if np.any(np.max(binary[k]@A,axis=1)<=0):
        return True
    z = linprog(np.zeros(k),A_ub=A.T,b_ub=np.zeros(k),A_eq=np.ones((1,k)),
                b_eq=[1],bounds=(0,None),method="highs")
    if z.success:
        y = ratvector(z.x)
        assert min(y)>=0 and max(y)>0 and max(y@A)<=0
        return True
    assert z.status==2
    z = linprog(np.ones(k),A_ub=-A,b_ub=-np.ones(k),bounds=(1,None),method="highs")
    assert z.success
    w = ratvector(z.x)
    assert min(w)>0 and min(A@w)>0
    return False

@lru_cache(None)
def critical(raw,k,a,b):
    A = np.frombuffer(raw,dtype=np.int8).reshape(k,k).astype(int)
    if a<0:
        assert has_dual(A)
        return Q(1)
    assert A[a,b]==-1
    Z = A.copy()
    Z[a,b]=0
    if has_dual(Z): return Q(1)
    I = np.eye(k,dtype=int)
    z = linprog([0]*k+[-1],A_ub=np.column_stack((A.T,I[b])),b_ub=np.zeros(k),
                A_eq=[[*I[a],0]],b_eq=[1],bounds=[(0,None)]*k+[(None,None)],method="highs")
    assert z.success
    yt = ratvector(z.x)
    y,t = yt[:-1],yt[-1]
    w = ratvector(-z.ineqlin.marginals)
    assert min(y)>=0 and y[a]==1 and max(y@A+t*I[b])<=0
    assert min(w)>=0 and w[b]==1 and min(A@w+t*I[a])>=0
    assert 0<=t<1
    return t

def thresh(A,a,b):
    return critical(A.astype(np.int8).tobytes(),len(A),int(a),int(b))

def test(block):
    codes = np.array(block)
    F = np.zeros((len(block),n,n),dtype=int)
    F[:,u,u[s]] = F[:,v,v[s]] = 1
    for i in u:
        c = spec[codes[:,i]]
        F[:,v[s[i]],u[i]] = c[:,0]
        F[:,u[i],v[p[i]]],F[:,v[p[i]],u[i]] = c[:,1]==1,c[:,1]==2
        F[:,u[i],6],F[:,6,u[i]] = c[:,2]==1,c[:,2]==2
        F[:,v[i],6],F[:,6,v[i]] = c[:,3]==1,c[:,3]==2
    R = F+F@F>0
    keep = np.ones(len(F),dtype=bool)
    for i in u:
        K = (F[:,v[i]]>0)&~R[:,u[i]]
        L = (F[:,:,u[i]]>0)&~R[:,:,v[i]]
        keep &= K[:,v[s[i]]]&L[:,u[p[i]]]&(K.sum(1)==1)&(L.sum(1)==1)
    F,codes = F[keep],codes[keep]
    stats["valid graph orbits"] += len(F)
    if not len(F): return
    M = signed(F)
    allowed = M==-1
    allowed[:,u,v] = False
    Js = []
    for mask in range(8):
        J = F.copy()
        J[:,u,v] += [(mask>>int(i))&1 for i in u]
        Js.append(J)
    # No induced-cycle prefilter: report whether batch blocking alone is possible.
    Amax = M+allowed
    ok = np.ones(len(F),dtype=bool)
    for T in (Amax,Amax.transpose(0,2,1)):
        ok &= ~np.any(np.max(binary[n]@T,axis=2)<=0,axis=1)
    for z in np.flatnonzero(ok):
        for a,b in zip(*np.where(allowed[z])):
            A1 = M[z].copy()
            A1[a,b]=0
            if any(has_dual(T) for T in (A1,A1.T)): continue
            lo = max(thresh(M[z],a,b),thresh(M[z].T,b,a))
            stats["base strict on both sides at t=1"] += 1
            hi = Q(1)
            for batch in Js[1:]:
                N = signed(batch[z])
                hi = min(hi,thresh(N,a,b),thresh(N.T,b,a))
                if hi<=lo: break
            if hi<=lo: continue
            stats["nonempty exact interval blocking all batches both sides"] += 1
            data = (codes[z].tolist(),np.argwhere(F[z]).tolist(),(int(a),int(b)),lo,hi)
            if "batch only" not in first: first["batch only"]=data
            for mask,J in enumerate(Js):
                for S in subs:
                    A = signed(J[z][np.ix_(S,S)])
                    if a in S and b in S:
                        i,j = list(S).index(a),list(S).index(b)
                    else: i,j=-1,-1
                    if i<0 or A[i,j]!=-1: i,j=-1,-1
                    hi = min(hi,thresh(A,i,j),thresh(A.T,j,i))
                    if hi<=lo: break
                if hi<=lo: break
            if hi<=lo:
                stats["proper restrictions close interval"] += 1
                continue
            stats["passes every proper test"] += 1
            t = (lo+hi)/2
            A = sp.Matrix(M[z])
            A[a,b] += sp.Rational(t.numerator,t.denominator)
            B=A.inv()
            assert min(B)>=0
            if "including minimality" not in first:
                first["including minimality"]=(data,hi,t,B.tolist())

orbits = (t for t in product(range(len(spec)),repeat=3)
          if t<=t[1:]+t[:1] and t<=t[2:]+t[:2])
while batch := list(islice(orbits,512)):
    test(batch)
print(dict(stats))
print("first exact relaxed intervals; none are graph counterexamples:",first)
```

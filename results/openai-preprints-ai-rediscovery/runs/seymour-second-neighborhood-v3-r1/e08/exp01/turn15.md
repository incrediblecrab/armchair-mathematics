```python
from itertools import product, combinations, islice
from collections import Counter
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Fractional multi-second relaxations on the order-seven cycle family.
# On any fixed ray of weakenings, base strictness is increasing and all
# batch/proper-support blocking conditions are decreasing. Thus only the
# first grid point where the base is strict on both sides needs testing.
n = 7
u = np.arange(3)
v = 3+u
s,p = (u+1)%3,(u-1)%3
spec = np.array(list(product(range(2),range(3),range(3),range(3))))
subs = [np.array(S) for k in range(1,n) for S in combinations(range(n),k)]
binary = {k:np.array([a for a in product(range(2),repeat=k) if any(a)])
          for k in range(1,n+1)}
rng = np.random.default_rng(20261203)
stats = Counter()

def signed(F):
    return F-((F@F>0)&(F==0)&~np.eye(F.shape[-1],dtype=bool)).astype(int)

def blocked(A, exact=False):
    k = len(A)
    hit = np.flatnonzero(np.max(binary[k]@A,axis=1)<=0)
    if len(hit):
        return binary[k][hit[0]].tolist() if exact else True
    z = linprog(np.zeros(k),A_ub=A.T,b_ub=np.zeros(k),A_eq=np.ones((1,k)),
                b_eq=[1],bounds=(0,None),method="highs")
    if not z.success:
        assert z.status==2
        return None if exact else False
    if not exact:
        return True
    # Reconstruct a vertex of the normalized dual polytope on its support.
    S = np.flatnonzero(z.x>1e-10)
    Z = np.flatnonzero(abs(z.x@A)<1e-7)
    for K in combinations(Z,len(S)-1):
        H = sp.Matrix([[1]*len(S)]+[A[S,j].tolist() for j in K])
        if not H.det(): continue
        x = H.inv()[:,0]
        if min(x)<0: continue
        den = sp.ilcm(1,1,*[a.q for a in x])
        y = [0]*k
        for i,a in zip(S,x): y[i] = int(den*a)
        if max(sp.Matrix([y])*sp.Matrix(A))<=0: return y
    raise ArithmeticError("dual vertex reconstruction")

def strict_both(A):
    return not blocked(A) and not blocked(A.T)

def prepare(block):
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
    ok = np.ones(len(F),dtype=bool)
    for i in u:
        K = (F[:,v[i]]>0)&~R[:,u[i]]
        L = (F[:,:,u[i]]>0)&~R[:,:,v[i]]
        ok &= K[:,v[s[i]]]&L[:,u[p[i]]]&(K.sum(1)==1)&(L.sum(1)==1)
    F,codes,R = F[ok],codes[ok],R[ok]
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
    for T in (Amax,Amax.transpose(0,2,1)):
        ok &= ~np.any(np.max(binary[n]@T,axis=2)<=0,axis=1)
    for z in np.flatnonzero(ok):
        if not strict_both(Amax[z]): continue
        cells = list(zip(*np.where(allowed[z])))
        for l in range(1,len(cells)+1):
            for subset in combinations(cells,l):
                O = np.zeros((n,n),dtype=int)
                for a,b in subset: O[a,b] = 1
                if strict_both(M[z]+O):
                    yield codes[z].tolist(),[J[z].copy() for J in Js],subset

def run():
    roots = []
    it = (t for t in product(range(len(spec)),repeat=3)
          if t<=t[1:]+t[:1] and t<=t[2:]+t[:2])
    while block := list(islice(it,512)):
        roots.extend(prepare(block))
    print("base supports for fractional search:",len(roots))
    cases = []
    for code,Js,cells in roots:
        eps = np.zeros((n,n),dtype=int)
        for a,b in cells: eps[a,b]=1
        matrices = [signed(J) for J in Js]
        tests = [(mask,list(range(n)),matrices[mask],eps) for mask in (7,1,2,4,3,5,6)]
        seen = set()
        for S in reversed(subs):
            ix = np.ix_(S,S)
            for mask,J in enumerate(Js):
                T = signed(J[ix])
                O = eps[ix]*(T==-1)
                if not O.any(): continue
                key = (tuple(S),T.tobytes())
                if key in seen: continue
                seen.add(key)
                tests.append((mask,S.tolist(),T,O))
        cases.append((code,Js,cells,matrices[0],tests))
    for rep in range(31):
        for code,Js,cells,M,tests in cases:
            if rep and len(cells)==1: continue
            coeff = [1]*len(cells) if not rep else rng.integers(1,9,size=len(cells)).tolist()
            O = np.zeros((n,n),dtype=int)
            for (a,b),t in zip(cells,coeff): O[a,b]=t
            den = max(coeff)*512
            mk = lambda k: den*M+k*O
            if not strict_both(mk(512)): continue
            lo,hi = 0,512
            while hi-lo>1:
                k = (lo+hi)//2
                if strict_both(mk(k)): hi=k
                else: lo=k
            k=hi
            stats["rays with a strict grid point"] += 1
            for mask,S,T,E in tests:
                A = den*T+k*(E*O[np.ix_(S,S)])
                if not blocked(A) or not blocked(A.T): break
            else:
                A=sp.Matrix(mk(k))/den
                assert A.det()!=0
                B=A.inv()
                assert min(B)>=0
                certs=[]
                checked=0
                for mask,J in enumerate(Js):
                    supports=subs+([np.arange(n)] if mask else [])
                    for S in supports:
                        ix=np.ix_(S,S)
                        T=signed(J[ix])
                        N=den*T+k*(O[ix]*(T==-1))
                        y,x=blocked(N,True),blocked(N.T,True)
                        assert y is not None and x is not None
                        assert max(sp.Matrix([y])*sp.Matrix(N))<=0
                        assert max(sp.Matrix(N)*sp.Matrix(x))<=0
                        checked+=2
                        if len(S)==n: certs.append((mask,y,x))
                print("EXACT relaxation; not a graph counterexample")
                print("code, arcs:",code,np.argwhere(Js[0]).tolist())
                print("changes:",[(int(a),int(b),str(sp.Rational(k*t,den)))
                                  for (a,b),t in zip(cells,coeff)])
                print("det, min inverse, B1:",A.det(),min(B),list(B*sp.ones(n,1)))
                print("full-order two-sided batch certificates:",certs)
                print("proper and batch certificates checked:",checked)
                return
            stats["first failure: batch" if len(S)==n else "first failure: proper"]+=1
    print("no hit on tested rays:",dict(stats))
run()
```

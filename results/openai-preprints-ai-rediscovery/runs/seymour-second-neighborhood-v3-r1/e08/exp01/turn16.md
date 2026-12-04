```python
from itertools import product, combinations, islice
from collections import Counter
from functools import lru_cache
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Repeat the fractional search using a bounded, scaled matrix-game LP.
# Feasibility with zero right-hand side was numerically unstable. Here
# LP values only guide the search; acceptance requires exact certificates.
n = 7
u = np.arange(3)
v = 3+u
s,p = (u+1)%3,(u-1)%3
spec = np.array(list(product(range(2),range(3),range(3),range(3))))
subs = [np.array(S) for k in range(1,n) for S in combinations(range(n),k)]
binary = {k:np.array([a for a in product(range(2),repeat=k) if any(a)])
          for k in range(1,n+1)}
stats = Counter()

def signed(F):
    return F-((F@F>0)&(F==0)&~np.eye(F.shape[-1],dtype=bool)).astype(int)

def game(A):
    k = len(A)
    scale = max(1,int(np.max(abs(A))))
    # min t subject to y'A <= t*1, y in the simplex
    L = np.column_stack((A.T/scale,-np.ones(k)))
    for method in ("highs-ds","highs-ipm"):
        z = linprog([0]*k+[1],A_ub=L,b_ub=np.zeros(k),A_eq=[[1]*k+[0]],
                    b_eq=[1],bounds=[(0,1)]*k+[(-1,1)],method=method)
        if z.success: return z.x,scale
    raise ArithmeticError((A,z.message))

def exact_dual(A):
    k = len(A)
    hit = np.flatnonzero(np.max(binary[k]@A,axis=1)<=0)
    if len(hit): return binary[k][hit[0]].tolist()
    y,scale = game(A)
    # Restrict first to the numerical active rows/columns. Every candidate
    # is checked exactly. Exhausting all supports is the exact fallback.
    if y[-1]>1.e-6: return None
    ids = list(range(k))
    S0 = tuple(np.flatnonzero(y[:-1]>1.e-9))
    K0 = tuple(np.flatnonzero(abs(y[:-1]@A)<1.e-7*scale))
    def solve(S,K):
        H=sp.Matrix([[1]*len(S)]+[[int(A[i,j]) for i in S] for j in K])
        if not H.det(): return None
        x=H.inv()[:,0]
        if min(x)<0: return None
        den=sp.ilcm(1,1,*[a.q for a in x])
        w=[0]*k
        for i,a in zip(S,x): w[i]=int(a*den)
        if max(sp.Matrix([w])*sp.Matrix(A))<=0: return w
    if S0:
        for K in combinations(K0,len(S0)-1):
            w=solve(S0,K)
            if w is not None: return w
    if y[-1]<-1.e-9:
        w=[max(0,round(float(i)*10**12)) for i in y[:-1]]
        if max(w)>0 and max(sp.Matrix([w])*sp.Matrix(A))<=0: return w
    for l in range(1,k+1):
        for S in combinations(ids,l):
            for K in combinations(ids,l-1):
                w=solve(S,K)
                if w is not None: return w
    return None

@lru_cache(maxsize=40000)
def blocked_key(k,raw):
    A=np.frombuffer(raw,dtype=np.int32).reshape(k,k)
    if np.any(np.max(binary[k]@A,axis=1)<=0): return True
    y,_=game(A)
    return y[-1]<=2.e-10

def blocked(A):
    return blocked_key(len(A),A.astype(np.int32).tobytes())

def strict2(A): return not blocked(A) and not blocked(A.T)

def prepare(block):
    codes=np.array(block)
    F=np.zeros((len(block),n,n),dtype=int)
    F[:,u,u[s]]=F[:,v,v[s]]=1
    for i in u:
        c=spec[codes[:,i]]
        F[:,v[s[i]],u[i]]=c[:,0]
        F[:,u[i],v[p[i]]],F[:,v[p[i]],u[i]]=c[:,1]==1,c[:,1]==2
        F[:,u[i],6],F[:,6,u[i]]=c[:,2]==1,c[:,2]==2
        F[:,v[i],6],F[:,6,v[i]]=c[:,3]==1,c[:,3]==2
    R=F+F@F>0
    ok=np.ones(len(F),dtype=bool)
    for i in u:
        K=(F[:,v[i]]>0)&~R[:,u[i]]
        L=(F[:,:,u[i]]>0)&~R[:,:,v[i]]
        ok &= K[:,v[s[i]]]&L[:,u[p[i]]]&(K.sum(1)==1)&(L.sum(1)==1)
    F,codes=F[ok],codes[ok]
    if not len(F): return
    M=signed(F)
    allowed=M==-1
    allowed[:,u,v]=False
    Js=[]
    for mask in range(8):
        J=F.copy()
        J[:,u,v] += [(mask>>int(i))&1 for i in u]
        Js.append(J)
        for S in subs:
            if len(S)<3: continue
            X=J[:,S[:,None],S]
            ii=np.flatnonzero(np.all(X.sum(1)==1,axis=1)&np.all(X.sum(2)==1,axis=1))
            if len(ii):
                g,a,b=np.where((X[ii]@X[ii])>0)
                allowed[ii[g],S[a],S[b]]=False
    T=M+allowed
    ok=np.ones(len(F),dtype=bool)
    for A in (T,T.transpose(0,2,1)):
        ok &= ~np.any(np.max(binary[n]@A,axis=2)<=0,axis=1)
    for i in np.flatnonzero(ok):
        if not strict2(T[i]): continue
        cells=list(zip(*np.where(allowed[i])))
        for l in range(1,len(cells)+1):
            for P in combinations(cells,l):
                O=np.zeros((n,n),dtype=int)
                for a,b in P: O[a,b]=1
                if strict2(M[i]+O):
                    yield codes[i].tolist(),[J[i].copy() for J in Js],P

def run():
    it=(t for t in product(range(len(spec)),repeat=3)
        if t<=t[1:]+t[:1] and t<=t[2:]+t[:2])
    cases=[]
    while chunk:=list(islice(it,512)):
        for code,Js,P in prepare(chunk):
            O=np.zeros((n,n),dtype=int)
            for a,b in P: O[a,b]=1
            tests=[]
            seen=set()
            for S in [np.arange(n)]+list(reversed(subs)):
                ix=np.ix_(S,S)
                for mask in ((7,1,2,4,3,5,6) if len(S)==n else range(8)):
                    A=signed(Js[mask][ix])
                    E=O[ix]*(A==-1)
                    if not E.any() and len(S)<n: continue
                    key=(tuple(S),A.tobytes())
                    if key not in seen:
                        tests.append((mask,S,A,E))
                        seen.add(key)
            cases.append((code,Js,P,tests))
    print("prepared",len(cases),"candidate supports",flush=True)
    rng=np.random.default_rng(20261203)
    for rep in range(31):
        for code,Js,P,tests in cases:
            if rep and len(P)==1: continue
            coeff=[1]*len(P) if not rep else rng.integers(1,9,size=len(P)).tolist()
            O=np.zeros((n,n),dtype=int)
            for (a,b),c in zip(P,coeff): O[a,b]=c
            den=512*max(coeff)
            M=signed(Js[0])
            if not strict2(den*M+512*O): continue
            lo,hi=0,512
            while hi-lo>1:
                k=(lo+hi)//2
                if strict2(den*M+k*O): hi=k
                else: lo=k
            k=hi
            stats["tested rays"]+=1
            for mask,S,T,E in tests:
                N=den*T+k*(E*O[np.ix_(S,S)])
                if not blocked(N) or not blocked(N.T): break
            else:
                A=sp.Matrix(den*M+k*O)/den
                if not A.det(): continue
                B=A.inv()
                if min(B)<0: continue
                certs=[]
                count=0
                for mask,J in enumerate(Js):
                    supports=subs+([np.arange(n)] if mask else [])
                    for S in supports:
                        ix=np.ix_(S,S)
                        T=signed(J[ix])
                        N=den*T+k*(O[ix]*(T==-1))
                        y,x=exact_dual(N),exact_dual(N.T)
                        if y is None or x is None: break
                        assert min(y)>=0 and max(y)>0 and max(sp.Matrix([y])*sp.Matrix(N))<=0
                        assert min(x)>=0 and max(x)>0 and max(sp.Matrix(N)*sp.Matrix(x))<=0
                        count+=2
                        if len(S)==n:
                            assert max(sp.Matrix([y])*sp.Matrix(N)*B)<=0
                            assert max(B*sp.Matrix(N)*sp.Matrix(x))<=0
                            certs.append((mask,y,x))
                    else: continue
                    break
                else:
                    print("EXACT relaxed example, NOT a graph")
                    print("code, arcs:",code,np.argwhere(Js[0]).tolist())
                    print("weakenings:",[(int(a),int(b),str(sp.Rational(k*c,den)))
                                         for (a,b),c in zip(P,coeff)])
                    print("det, min inverse, B1:",A.det(),min(B),list(B*sp.ones(n,1)))
                    print("batch duals left/right:",certs)
                    print("proper and batch certificates checked:",count)
                    return
                continue
            stats["first failure: batch" if len(S)==n else "first failure: proper"]+=1
    print("search only, not a continuous exclusion:",dict(stats))
run()
```

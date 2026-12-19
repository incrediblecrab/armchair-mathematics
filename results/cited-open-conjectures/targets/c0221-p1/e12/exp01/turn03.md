```python
from itertools import permutations, combinations
from functools import lru_cache, reduce
from collections import Counter
from math import gcd, prod
from time import monotonic
import numpy as np
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

cache=lru_cache(None)
G=tuple(permutations(range(5)))
@cache
def parts(n,hi=100,L=5):
    if not n: return ((),)
    return tuple((i,)+u for i in range(min(n,hi),0,-1) for u in parts(n-i,i,L-1)) if L else ()
@cache
def weights(n):
    return tuple(tuple(sorted(t+(0,)*(5-len(t)))) for t in parts(n))
def sign(t):
    return (-1)**sum(a>b for i,a in enumerate(t) for b in t[i+1:])
@cache
def norm(t):
    return (sign(t),tuple(sorted(t))) if len(t)==len(set(t)) else (0,())
@cache
def tabs(l,w):
    ht=[sum(a>i for a in l) for i in range(max(l,default=0))]
    def rec(T,b):
        if len(T)==len(ht):
            if not any(b): yield T
            return
        for c in combinations([i for i,v in enumerate(b) if v],ht[len(T)]):
            if T and any(a>v for a,v in zip(T[-1],c)): continue
            z=list(b)
            for i in c: z[i]-=1
            yield from rec(T+(c,),z)
    return tuple(rec((),w))
@cache
def shuffles(n,h):
    out=[]
    for I in combinations(range(n),h):
        if I==tuple(range(h)): continue
        J=tuple(j for j in range(n) if j not in I)
        out.append((I,J,-sign(I+J)))
    return out
@cache
def straight(T):
    for j,(A,B) in enumerate(zip(T,T[1:])):
        for i,(a,b) in enumerate(zip(A,B)):
            if a<=b: continue
            U=A[i:]+B[:i+1]; out=Counter()
            for I,J,s in shuffles(len(U),len(A)-i):
                u,C=norm(A[:i]+tuple(U[t] for t in I))
                v,D=norm(tuple(U[t] for t in J)+B[i+1:])
                if u*v:
                    for Z,z in straight(T[:j]+(C,D)+T[j+2:]):
                        out[Z]+=s*u*v*z
            return tuple((Z,z) for Z,z in out.items() if z)
    return ((T,1),)
@cache
def transition(l,c,p,j,k):
    w=[0]*5
    for i in range(5): w[p[i]]=c[i]
    if k: w[j]-=k; w.append(k)
    F=tabs(l,c); H=tabs(l,tuple(w)); ix={T:i for i,T in enumerate(H)}
    M=np.zeros((len(H),len(F)),dtype='int64')
    for col,T in enumerate(F):
        U=tuple(tuple(p[a] for a in v) for v in T)
        for S in combinations((i for i,v in enumerate(U) if j in v),k):
            V=[]; sg=1
            for i,v in enumerate(U):
                if i in S: v=tuple(5 if a==j else a for a in v)
                s,v=norm(v); sg*=s; V.append(v)
            for Z,z in straight(tuple(V)): M[ix[Z],col]+=sg*z
    return M
@cache
def rho(beta,p):
    return transition(beta,(1,)*5,p,-1,0)
def piv(M):
    p=1009; U=M.copy()%p
    order=list(range(U.shape[0])); rows=[]; cols=[]; v=1
    for j in range(U.shape[1]):
        h=len(rows); nz=np.flatnonzero(U[h:,j])
        if not len(nz): continue
        i=h+int(nz[0])
        if i!=h:
            U[[h,i]]=U[[i,h]]; order[h],order[i]=order[i],order[h]
        u=int(U[h,j]); v=v*u%p; rows.append(order[h]); cols.append(j)
        nz=np.flatnonzero(U[h+1:,j])+h+1
        if len(nz):
            f=U[nz,j]*pow(u,-1,p)%p
            U[nz,j:]=(U[nz,j:]-f[:,None]*U[h,j:])%p
        if h+1==len(order): break
    return rows,cols,v
@cache
def stabilizer(c):
    return tuple(p for p in G if all(c[p[i]]==v for i,v in enumerate(c)))
@cache
def transport(c,a):
    return next(p for p in G if all(a[p[i]]==v for i,v in enumerate(c)))
def mx(A):
    return max(abs(int(A.min())),abs(int(A.max()))) if A.size else 0
def pencil(l,beta):
    n=sum(l); d=len(tabs(beta,(1,)*5)); N=0; slices={}
    for c in weights(n):
        f=len(tabs(l,c))
        if not f: continue
        H=stabilizer(c); S=np.zeros((f*d,f*d),dtype='int64')
        for p in H:
            U=transition(l,c,p,-1,0); V=rho(beta,p)
            assert mx(U)*mx(V)*len(H)<2**60
            S+=np.kron(U,V)
        r,rem=divmod(int(S.trace()),len(H)); assert rem==0
        if not r: continue
        _,P,_=piv(S); assert len(P)==r
        B=S[:,P].copy(); B//=np.gcd.reduce(np.abs(B),axis=0)
        slices[c]=(N,N+r,B); N+=r
    aa=[]; cc=[]
    for k in range(1,n+1):
        for b in weights(n-k):
            L=len(tabs(l,b+(k,)))*d
            if not L: continue
            A=np.zeros((L,N),dtype='int64'); C=A.copy()
            for j in range(5):
                a=b[:j]+(b[j]+k,)+b[j+1:]; c=tuple(sorted(a))
                if c not in slices: continue
                lo,hi,B=slices[c]; p=transport(c,a)
                U=transition(l,c,p,j,k); V=rho(beta,p)
                assert mx(U)*mx(V)*mx(B)*B.shape[0]*max(n,1)*5<2**60
                Z=np.kron(U,V)@B
                A[:,lo:hi]+=Z; C[:,lo:hi]+=b[j]*Z
            keep=np.any((A!=0)|(C!=0),axis=1)
            if np.any(keep): aa.append(A[keep]); cc.append(C[keep])
    if aa: return np.vstack(aa),np.vstack(cc)
    A=np.zeros((0,N),dtype='int64'); return A,A.copy()
def prim(v):
    g=reduce(gcd,v,0)
    return v if g<=1 else v//g
def certify(A,C):
    R,P,det=piv(A); r=len(P); N=A.shape[1]; h=N-r
    if not h: return r,det,0
    F=[j for j in range(N) if j not in P]
    if r:
        J,den=DomainMatrix.from_list(A[np.ix_(R,P)].tolist(),ZZ).inv_den()
        J=np.array(J.to_Matrix().tolist(),dtype=object)
        J=np.array([[int(v) for v in row] for row in J],dtype=object); den=int(den)
        g=reduce(gcd,J.flat,den); J//=g; den//=g
    else: J=np.empty((0,0),dtype=object); den=1
    AA=A.astype(object); CC=C.astype(object)
    V=np.zeros((N,h),dtype=object); V[F,:]=den*np.eye(h,dtype=object)
    if r: V[P,:]=-J@AA[np.ix_(R,F)]
    assert not np.any(AA@V)
    basis={}; queue=[]
    def add(v):
        v=prim(v)
        for i in sorted(basis):
            if v[i]:
                u=basis[i]; g=gcd(v[i],u[i])
                v=prim((u[i]//g)*v-(v[i]//g)*u)
        nz=np.flatnonzero(v)
        if len(nz):
            basis[int(nz[0])]=v; queue.append(v)
    for v in V.T: add(v.copy())
    assert len(queue)==h
    for v in queue:
        Cv=CC@v; w=np.zeros(N,dtype=object)
        if r: w[P]=-J@Cv[R]
        if np.any(AA@w+den*Cv):
            for t in (1,2,3,5,11,101):
                S,Q,z=piv(A+t*C)
                if len(Q)>r:
                    S=S[:r+1]; Q=Q[:r+1]; z=piv((A+t*C)[np.ix_(S,Q)])[2]
                    print("JUMP",l,beta,A.shape,r,det,t,S,Q,z,flush=True)
                    raise SystemExit
            raise ArithmeticError(("residual without sampled jump",l,beta))
        add(w)
    return r,det,len(queue)

start=monotonic(); results={}
priority={(6,):(2,2,1),(7,):(2,1,1,1)}
for n in [6,7,0,1,2,3,4,5,8,9,10]:
    betas=parts(5)
    if (n,) in priority:
        b=priority[(n,)]; betas=(b,)+tuple(x for x in betas if x!=b)
    counts=Counter(); live=[]
    for l in parts(n):
        if monotonic()-start>267:
            print("STOP BEFORE",l,"degree",n,"partial",counts,live,flush=True)
            raise SystemExit
        total=0
        for beta in betas:
            A,C=pencil(l,beta)
            r,z,k=certify(A,C); N=A.shape[1]; h=N-r
            total+=N*len(tabs(beta,(1,)*5))
            counts['blocks']+=1; counts['nonzero']+=bool(h); counts['sum_h']+=h
            if h:
                live.append((l,beta,h))
                if beta==priority.get((n,)):
                    print("PRIORITY lambda,beta,rows,N,R,minor,closure",l,beta,len(A),N,r,z,k,flush=True)
            results[l,beta]=(N,r,z,k)
        u=l+(0,)*(5-len(l))
        from fractions import Fraction
        assert total==prod(Fraction(u[i]-u[j]+j-i,j-i) for i in range(5) for j in range(i+1,5))
        straight.cache_clear(); transition.cache_clear(); tabs.cache_clear()
        if n>=9:
            print("ROW COMPLETE",l,"elapsed",round(monotonic()-start,1),flush=True)
    print("DEGREE",n,dict(counts),"elapsed",round(monotonic()-start,1),flush=True)
    if n>=8: print("nonzero blocks",live,flush=True)
print("ALL CERTIFIED",len(results),flush=True)
```

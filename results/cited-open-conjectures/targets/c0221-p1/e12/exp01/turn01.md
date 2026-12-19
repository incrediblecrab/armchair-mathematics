```python
from pathlib import Path
import tempfile
root = Path(tempfile.mkdtemp(prefix="s5lift_", dir="."))
(root / "blocks.py").write_text(r'''
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter
from math import gcd
import numpy as np

cache = lru_cache(None)
perms = tuple(permutations(range(5)))
eye = tuple(range(5))

def parts(n, top=None, length=5):
    if n == 0:
        yield ()
    elif length:
        for i in range(min(n, top if top is not None else n), 0, -1):
            for rest in parts(n-i, i, length-1):
                yield (i,)+rest

def contents(n):
    for t in parts(n):
        yield tuple(reversed(t+(0,)*(5-len(t))))

def sign(a):
    return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])

@cache
def tabs(lam, weight):
    heights = tuple(sum(x>i for x in lam) for i in range(max(lam,default=0)))
    def gen(cols, w):
        if len(cols)==len(heights):
            if not any(w):
                yield cols
            return
        for c in combinations((i for i,v in enumerate(w) if v), heights[len(cols)]):
            if cols and any(a>b for a,b in zip(cols[-1],c)):
                continue
            z=list(w)
            for i in c: z[i]-=1
            yield from gen(cols+(c,),tuple(z))
    return tuple(gen((),weight))

def norm(a):
    if len(set(a)) != len(a): return 0, ()
    return sign(a), tuple(sorted(a))

@cache
def straight(T):
    # Alternating shuffle of the tail of the left flag minor and the
    # head of the right one. Every nonidentity term decreases the left column.
    for j,(A,B) in enumerate(zip(T,T[1:])):
        for i,(a,b) in enumerate(zip(A,B)):
            if a<=b: continue
            U=A[i:]+B[:i+1]; h=len(A)-i
            out=Counter()
            for I in combinations(range(len(U)), h):
                if I==tuple(range(h)): continue
                J=tuple(t for t in range(len(U)) if t not in I)
                sa,C=norm(A[:i]+tuple(U[t] for t in I))
                sb,D=norm(tuple(U[t] for t in J)+B[i+1:])
                if sa*sb:
                    fac=-sa*sb*sign(I+J)
                    for V,v in straight(T[:j]+(C,D)+T[j+2:]):
                        out[V]+=fac*v
            return tuple((V,v) for V,v in out.items() if v)
    return ((T,1),)

@cache
def transition(lam,c,p,j,k):
    # Apply p to the five column labels, then take Y-degree k in X_j -> X_j+Y.
    w=[0]*5
    for i in range(5): w[p[i]]=c[i]
    if k: w[j]-=k; w.append(k)
    F=tabs(lam,c); G=tabs(lam,tuple(w)); ix={T:i for i,T in enumerate(G)}
    M=np.zeros((len(G),len(F)),dtype=np.int64)
    for col,T in enumerate(F):
        U=tuple(tuple(p[a] for a in v) for v in T)
        for S in combinations((i for i,v in enumerate(U) if j in v), k):
            V=[]; sg=1
            for i,v in enumerate(U):
                if i in S: v=tuple(5 if a==j else a for a in v)
                s,v=norm(v); sg*=s; V.append(v)
            for Z,z in straight(tuple(V)):
                M[ix[Z],col]+=sg*z
    return M

def rho(beta,p):
    return transition(beta,(1,1,1,1,1),p,-1,0)

def pivots(M,p=1009):
    U=np.array(M%p,dtype=np.int64,copy=True)
    order=list(range(U.shape[0])); rows=[]; cols=[]; det=1
    for j in range(U.shape[1]):
        h=len(rows); nz=np.flatnonzero(U[h:,j])
        if not len(nz): continue
        i=h+int(nz[0])
        U[[h,i]]=U[[i,h]]
        order[h],order[i]=order[i],order[h]
        u=int(U[h,j]); det=(det*u)%p
        rows.append(order[h]); cols.append(j)
        nz=np.flatnonzero(U[h+1:,j])+h+1
        if len(nz):
            f=(U[nz,j]*pow(u,-1,p))%p
            U[nz,j:]=(U[nz,j:]-f[:,None]*U[h,j:])%p
        if h+1==U.shape[0]: break
    return rows,cols,det

def maxabs(M):
    return max(abs(int(M.min())),abs(int(M.max()))) if M.size else 0

def mm(A,B):
    if A.shape[1]*maxabs(A)*maxabs(B)>=2**60:
        return A.astype(object)@B.astype(object)
    return A@B

@cache
def source(lam,beta,c):
    kt=len(tabs(lam,c)); d=len(tabs(beta,(1,)*5)); n=kt*d
    H=[p for p in perms if all(c[i]==c[p[i]] for i in range(5))]
    S=np.zeros((n,n),dtype=np.int64)
    for p in H:
        S+=np.kron(transition(lam,c,p,-1,0),rho(beta,p))
    r,rem=divmod(int(S.trace()),len(H))
    assert not rem
    _,cols,_=pivots(S)
    assert len(cols)==r, ("bad source prime",lam,beta,c)
    B=S[:,cols].copy()
    for j in range(r):
        g=np.gcd.reduce(np.abs(B[:,j]))
        B[:,j]//=int(g)
    return B

@cache
def transport(c,a):
    return next(p for p in perms if all(c[i]==a[p[i]] for i in range(5)))

def pencil(lam,beta):
    n=sum(lam); d=len(tabs(beta,(1,)*5))
    slices={}; N=0
    for c in contents(n):
        B=source(lam,beta,c)
        if B.shape[1]:
            slices[c]=(N,N+B.shape[1],B); N+=B.shape[1]
    aa=[]; cc=[]
    for k in range(1,n+1):
        for b in contents(n-k):
            L=len(tabs(lam,b+(k,)))*d
            if not L: continue
            A=np.zeros((L,N),dtype=np.int64); C=A.copy()
            for j in range(5):
                a=tuple(v+k*(i==j) for i,v in enumerate(b))
                c=tuple(sorted(a))
                if c not in slices: continue
                lo,hi,B=slices[c]; p=transport(c,a)
                V=mm(np.kron(transition(lam,c,p,j,k),rho(beta,p)),B)
                assert maxabs(V)*max(1,n)*5<2**60
                A[:,lo:hi]+=V.astype(np.int64)
                C[:,lo:hi]+=b[j]*V.astype(np.int64)
            keep=np.any((A!=0)|(C!=0),axis=1)
            if np.any(keep):
                aa.append(A[keep]); cc.append(C[keep])
    if not aa:
        A=np.zeros((0,N),dtype=np.int64); return A,A.copy()
    return np.vstack(aa),np.vstack(cc)
''')
import sys, time, sympy as sp
sys.path.insert(0,str(root))
from blocks import *
from sympy.external.gmpy import GROUND_TYPES
print("workspace",root,"sympy",sp.__version__,"ground",GROUND_TYPES,flush=True)
start=time.monotonic()
for n,beta in [(6,(2,2,1)),(7,(2,1,1,1))]:
    for lam in parts(n):
        A,C=pencil(lam,beta)
        R,P,v=pivots(A)
        S,Q,w=pivots(A+2*C)
        print(lam,beta,A.shape,"rank mod 1009 at 0,2:",len(P),len(Q),
              "pivot minors:",v,w,flush=True)
print("seconds",round(time.monotonic()-start,2))
```

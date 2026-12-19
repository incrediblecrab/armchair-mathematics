```python
from itertools import combinations, permutations, product, groupby
from functools import lru_cache
from collections import defaultdict, deque
from math import gcd, comb
import time
import numpy as np
from sympy import Matrix

P = 65537
cases = [
    ((12,1,1,1),13,37625), ((13,1,1),15,48132),
    ((11,2,2),25,308), ((16,1,1),42,40120),
    ((12,2,1),39,65270), ((11,3,1),74,45617),
    ((10,4,1),88,5221), ((15,2,1),105,60923),
    ((14,3,1),195,24791),
]
def nz(D): return {k:v for k,v in D.items() if v}
def parity(v): return (-1)**sum(a>b for i,a in enumerate(v) for b in v[i+1:])
ps = [p+(3,4,5) for p in permutations(range(3))]
sg = [parity(p) for p in ps]
flags = [v for k in range(6,0,-1) for v in combinations(range(6),k)]
idx = {v:i for i,v in enumerate(flags)}
def order(v):
    return (idx[tuple(sorted(v))],parity(v)) if len(v)==len(set(v)) else (-1,0)
perm = [[order(tuple(p[j] for j in v)) for v in flags] for p in ps]
subst = [[order(tuple(5 if x==j else x for x in v)) if j in v and 5 not in v
          else (-1,0) for v in flags] for j in range(5)]

@lru_cache(None)
def relation(x,y):
    a,b=flags[x],flags[y]
    i=next((k for k in range(len(b)) if a[k]>b[k]),None)
    if i is None: return None
    belt=a[i:]+b[:i+1]; h=len(a)-i; D=defaultdict(int)
    for S in combinations(range(len(belt)),h):
        if S==tuple(range(h)): continue
        X,s=order(a[:i]+tuple(belt[k] for k in S))
        if not s: continue
        Y,t=order(tuple(v for k,v in enumerate(belt) if k not in S)+b[i+1:])
        if t:
            key=tuple(sorted((X,Y)))
            assert key<(x,y)
            D[key]-=s*t*(-1)**(sum(S)-h*(h-1)//2)
    return tuple(nz(D).items())

@lru_cache(maxsize=160000)
def straight(T):
    for i,(x,y) in enumerate(zip(T,T[1:])):
        rel=relation(x,y)
        if rel is None: continue
        rest=T[:i]+T[i+2:]; D=defaultdict(int)
        for pair,c in rel:
            for U,u in straight(tuple(sorted(rest+pair))): D[U]+=c*u
        return tuple(nz(D).items())
    return ((T,1),)

def renamed(T,p):
    R=perm[p]; t=1; u=[]
    for a in T:
        b,s=R[a]; t*=s; u.append(b)
    return tuple(sorted(u)),t

def proj(T,H):
    D=defaultdict(int)
    for p in H:
        U,t=renamed(T,p)
        for V,v in straight(U): D[V]+=v*t*sg[p]
    return nz(D)

def indep(D,ech):
    while D:
        k=min(D); a=D[k]
        if k not in ech:
            ech[k]=D; return True
        E=ech[k]; b=E[k]; g=gcd(a,b); a//=g; b//=g
        D={u:v*b for u,v in D.items()}
        for u,v in E.items(): D[u]=D.get(u,0)-a*v
        D=nz(D)
        if D:
            g=gcd(*D.values())
            if g>1: D={u:v//g for u,v in D.items()}
    return False

@lru_cache(None)
def strips(lam,n):
    return tuple(tuple(x for x in mu if x)
                 for mu in product(*(range(b,a+1) for a,b in zip(lam,lam[1:]+(0,))))
                 if sum(mu)==sum(lam)-n)

def tableaux(lam,w):
    if len(lam)>len(w): return
    if not w:
        if not lam: yield ()
        return
    j=len(w)-1
    for mu in strips(lam,w[-1]):
        for t in tableaux(mu,w[:-1]):
            u=list(t)+[()] *((lam[0] if lam else 0)-len(t))
            for i,a in enumerate(lam):
                for k in range(mu[i] if i<len(mu) else 0,a): u[k]+=(j,)
            yield tuple(u)

def sources(lam):
    K=(sum(lam)-3)//3; S=[]
    for a,b,c,d in product(range(K+1),repeat=4):
        e=K-a-b-c-d
        if not (a<=b<=c and e>=0): continue
        w=(3*a,3*b,3*c,1+3*d,2+3*e)
        H=[i for i,p in enumerate(ps) if all(w[j]==w[p[j]] for j in range(3))]
        ech={}
        for tab in tableaux(lam,w):
            T=tuple(idx[v] for v in tab)
            if len(H)==1 or indep(proj(T,H),ech): S.append((w,T))
    return S

def raw(T,j):
    fixed=[]; active=[]
    for a,g in groupby(T):
        h=len(list(g)); b,s=subst[j][a]
        if s: active.append((a,h,b,s))
        else: fixed.extend([a]*h)
    def walk(i,l,d,c):
        if i==len(active):
            if d and d%3==0: yield d,tuple(l),c
            return
        a,h,b,s=active[i]
        for k in range(h+1):
            yield from walk(i+1,l+[a]*(h-k)+[b]*k,d+k,c*comb(h,k)*s**k)
    yield from walk(0,fixed,0,1)

@lru_cache(None)
def outperms(w,j,d):
    v=list(w[:3])
    if j<3: v[j]-=d
    return tuple(i for i,p in enumerate(ps)
                 if v[p.index(0)]<=v[p.index(1)]<=v[p.index(2)])

def image(w,T):
    tmp=defaultdict(int)
    for j in range(5):
        if w[j]<3: continue
        for d,U,c in raw(T,j):
            for p in outperms(w,j,d):
                V,t=renamed(U,p); tmp[V,w[j]-d]+=c*t*sg[p]
    A=defaultdict(int); B=defaultdict(int)
    for (V,b),a in nz(tmp).items():
        for Z,z in straight(V): A[Z]+=z*a; B[Z]+=z*a*b
    return nz(A),nz(B)

def block(lam):
    S=sources(lam); L=[image(w,T) for w,T in S]
    rows=sorted({u for ab in L for d in ab for u in d})
    ri={u:i for i,u in enumerate(rows)}
    A=np.zeros((len(rows),len(S)),dtype=np.int64); B=np.zeros_like(A)
    for j,(a,b) in enumerate(L):
        for d,M in ((a,A),(b,B)):
            for u,v in d.items(): M[ri[u],j]=v
    straight.cache_clear()
    return S,A,B

def piv(M):
    M=M%P; nr,nc=M.shape; order=np.arange(nr); I=[]; J=[]; det=1
    for j in range(nc):
        k=len(I); h=np.flatnonzero(M[k:,j])
        if not len(h): continue
        i=k+int(h[0])
        if i!=k:
            M[[k,i]]=M[[i,k]]; order[[k,i]]=order[[i,k]]
        a=int(M[k,j]); I.append(int(order[k])); J.append(j); det=det*a%P
        h=k+1+np.flatnonzero(M[k+1:,j])
        if len(h):
            f=M[h,j]*pow(a,-1,P)%P
            M[h,j:]=(M[h,j:]-f[:,None]*M[k,j:])%P
    return I,J,det

def sparse(M):
    return [[(j,x) for j,x in enumerate(row) if x] for row in M]
def mul(M,v):
    return [sum(a*v[j] for j,a in row) for row in M]
def primitive(v):
    g=gcd(*v)
    if g>1: v=[x//g for x in v]
    return v
def extend(v,E):
    for i in sorted(E):
        if v[i]:
            w=E[i]; g=gcd(w[i],v[i]); a=w[i]//g; b=v[i]//g
            v=primitive([a*x-b*y for x,y in zip(v,w)])
    i=next((i for i,x in enumerate(v) if x),None)
    if i is not None:
        E[i]=primitive(v)
        return E[i]

def certify(lam,R,minor):
    S,A,B=block(lam); m,n=A.shape
    I,J,d=piv(A); assert (len(J),d)==(R,minor)
    F=[j for j in range(n) if j not in J]
    shells=defaultdict(list)
    for j,(w,T) in enumerate(S): shells[sum(x*x for x in w)].append(j)
    assert all(len(piv(A[:,L])[1])==len(L) for L in shells.values())

    C=Matrix(A[np.ix_(I,J)].tolist()).to_DM().to_sparse()
    U,den=C.inv_den(method="rref")
    den=int(den); assert den
    U=sparse([[int(x) for x in row] for row in U.to_Matrix().tolist()])
    Ar=sparse(A.tolist()); Br=sparse(B.tolist())
    E={}; queue=deque(); BE={}
    for f in F:
        z=[0]*n; z[f]=den
        for j,y in zip(J,mul(U,[-int(A[i,f]) for i in I])): z[j]=y
        z=primitive(z)
        assert not any(mul(Ar,z))
        extend(mul(Br,z),BE)
        v=extend(z,E); assert v is not None
        queue.append(v)

    checked=0
    while queue:
        v=queue.popleft(); b=mul(Br,v)
        y=[0]*n
        for j,a in zip(J,mul(U,[-b[i] for i in I])): y[j]=a
        err=[a+den*c for a,c in zip(mul(Ar,y),b)]
        if any(err):
            print("CLOSURE OBSTRUCTION for fixed free-zero section",lam,
                  "basis step",checked,"first residual",next((i,a) for i,a in enumerate(err) if a),flush=True)
            return
        checked+=1
        w=extend(y,E)
        if w is not None: queue.append(w)
    assert checked==len(E)
    print("CERTIFIED",lam,"matrix",m,n,"rank",R,"delta",len(F),
          "constant-kernel dimension",len(F)-len(BE),"lift-span",len(E),
          "pivot minor mod p",d,flush=True)

t=time.monotonic()
for args in cases:
    certify(*args)
print("elapsed",round(time.monotonic()-t,2))
```

```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix

# Independent affine-dimension audit. Use no stretched counts and no
# multiplicity-one or multiplicity-two stretching results in this audit.
@lru_cache(None)
def lr(A,B,C):
    if sum(A)+sum(B)!=sum(C) or any(x>y for x,y in zip(A,C)):
        return 0
    cells=[(i,j) for i in range(len(C)) for j in range(C[i]-1,A[i]-1,-1)]
    val,used={},[0]*len(B)
    def rec(k):
        if k==len(cells):
            return 1
        i,j=cells[k]
        ans=0
        for t in range(val.get((i-1,j),-1)+1,val.get((i,j+1),len(B)-1)+1):
            if used[t]>=B[t] or (t and used[t]>=used[t-1]):
                continue
            used[t]+=1
            val[i,j]=t
            ans+=rec(k+1)
            used[t]-=1
            del val[i,j]
        return ans
    return rec(0)

horn=[]
for r in range(1,6):
    subs=list(combinations(range(6),r))
    parts=[tuple(6-r+j-i for j,i in enumerate(I)) for I in subs]
    pairs={}
    for i,A in enumerate(parts):
        for j,B in enumerate(parts):
            for C in parts:
                if lr(A,B,C):
                    pairs.setdefault(C,[]).append((i,j))
    ix=[(i,j,k,n) for C,P in pairs.items() for i,j in P
        for k,n in pairs[tuple(6-r-x for x in reversed(C))]]
    H=np.array([[sum(i<h for i in I) for h in range(7)] for I in subs])
    horn.append((r,H[np.array(ix)]))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def prim(x):
    g=gcd(*x)
    return tuple(v//g for v in x)
eye=[tuple(int(i==j) for j in range(6)) for i in range(6)]

def representatives(P,Q):
    p,q=P
    s,t=Q
    h=(2,p,p+q,2,s,s+t)
    cand=set()
    for r,H in horn:
        V=r*np.array(h)-6*H[:,(0,1,1,2,3,3),h]
        cand.update(prim(row) for row in np.unique(V,axis=0).tolist() if min(row)<0)
    rows=[]
    for row in sorted(cand,key=lambda x:(sum(x),x)):
        if not any(all(v<=w for v,w in zip(old,row)) for old in rows):
            rows.append(row)
    rays={x:63^(1<<i) for i,x in enumerate(eye)}
    for t,row in enumerate(rows,6):
        vals={x:dot(x,row) for x in rays}
        pos=[x for x in rays if vals[x]>0]
        neg=[x for x in rays if vals[x]<0]
        new={x:m|((1<<t) if vals[x]==0 else 0)
             for x,m in rays.items() if vals[x]>=0}
        for x in pos:
            for y in neg:
                common=rays[x]&rays[y]
                if not any(m&common==common for z,m in rays.items() if z not in (x,y)):
                    z=prim([vals[x]*v-vals[y]*u for u,v in zip(x,y)])
                    new[z]=common|(1<<t)
        rays=new
    R=list(rays)
    masks={sum(1<<j for j,x in enumerate(R) if dot(x,row)==0) for row in eye+rows}
    @lru_cache(None)
    def tri(face):
        apex=face&-face
        if apex==face:
            return (face,)
        fs=[]
        for f in sorted({face&m for m in masks if 0<(face&m)<face},
                        key=int.bit_count,reverse=True):
            if not any(f&g==f for g in fs):
                fs.append(f)
        return tuple(apex|s for f in fs if not f&apex for s in tri(f))
    out=[]
    for x in R:
        k=6//gcd(6,dot(h,x))
        out.append(tuple(k*v for v in x)+(k*dot(h,x)//6,))
    seeds=set()
    sims=tri((1<<len(R))-1)
    for sim in sims:
        U=[v for j,v in enumerate(out) if sim>>j&1]
        M=Matrix(U)
        g=0
        for cols in combinations(range(7),len(U)):
            g=gcd(g,int(M[:,cols].det(method="domain-ge")))
            if g==1:
                break
        assert g==1
        for k in range(1,len(U)+1):
            for supp in combinations(U,k):
                y=tuple(map(sum,zip(*supp)))
                if min(y[:6])>0:
                    seeds.add(y)
    return out,seeds,len(sims)

def system(P,Q):
    # Rows are homogeneous forms in (y,E), y=(a,u-v,v,b,w-z,z,L).
    I=np.eye(13,dtype=np.int64)
    a,d,v,b,e,z,L=I[:7]
    T=list(I[7:])
    O=0*a
    rows=set()
    def ge(x):
        rows.add(tuple(x.tolist()))
    for E,R,U,V,(p,q) in [(T,a,d+v,v,P),([L-x for x in T[::-1]],b,e+z,z,Q)]:
        E=list(E)+[O]
        F=[U]*p+[V]*q+[O]*(6-p-q)
        eq=sum(E)-sum(F)-2*R
        ge(eq); ge(-eq)
        for k in range(6):
            ge(E[k]-F[k]); ge(E[k]-E[k+1])
            if k>=2:
                ge(F[k-2]-E[k])
        # Exact linear expansion of the three Pieri triangle inequalities.
        for i in (0,p,p+q):
            J=[j for j in range(6) if j not in (i,i-1)]
            fixed=E[i]+(F[i-1] if i else O)
            for vals in product(*[(F[j],E[j+1]) for j in J]):
                ge(sum(F)+R-fixed-sum(vals))
    rows=np.array(sorted(rows),dtype=np.int64)
    N,group=np.unique(rows[:,7:],axis=0,return_inverse=True)
    return N,-rows[:,:7],group.ravel()

@lru_cache(maxsize=180)
def partitions(L,S):
    out=[]
    def visit(prefix,cap,left,n):
        if n==1:
            if 0<=left<=cap:
                out.append(prefix+(left,))
            return
        for x in range((left+n-1)//n,min(cap,left)+1):
            visit(prefix+(x,),x,left-x,n-1)
    visit((),L,S,6)
    return np.array(out,dtype=np.int64).reshape(-1,6)

@lru_cache(None)
def affine_certificate(normals):
    # A positive dependence makes every listed inequality a global
    # equality on this fiber. LP only proposes the integer certificate.
    N=np.array(normals,dtype=np.int64)
    sol=linprog(np.ones(len(N)),A_eq=N.T,b_eq=np.zeros(6),
                bounds=(1,None),method="highs")
    assert sol.success
    v=[Fraction(float(x)).limit_denominator(100000) for x in sol.x]
    D=lcm(*(x.denominator for x in v))
    Y=np.array([int(D*x) for x in v],dtype=object)
    assert min(Y)>0 and all(Y@N==0)
    return 6-Matrix(normals).rank(),max(Y)

roots=np.array([np.array(x)-y for x in eye for y in eye if x!=y])
allmoves=np.array([x for x in product(range(-2,3),repeat=6) if sum(x)==0 and any(x)])
hist,root_hist=Counter(),Counter()
nsim=ray_checks=0
max_multiplier=0
types=[(p,h-p) for h in (3,4,5) for p in range(1,h)]
for P,Q in combinations_with_replacement(types,2):
    rays,seeds,k=representatives(P,Q)
    nsim+=k
    N,W,G=system(P,Q)
    safe_roots=roots[(N@roots.T>=-1).all(axis=0)]
    safe=allmoves[(N@allmoves.T>=-1).all(axis=0)]
    def fiber(y):
        a,d,v,b,e,z,L=y
        S=2*a+P[0]*d+sum(P)*v
        T=partitions(L,S)
        rhs=np.full(len(N),-10**8,dtype=np.int64)
        np.maximum.at(rhs,G,W@np.array(y))
        return T[(T@N.T>=rhs).all(axis=1)],rhs
    for ray in rays:
        B,_=fiber(ray)
        assert len(B)>0
        ray_checks+=1
    for y in sorted(seeds):
        B,rhs=fiber(y)
        n=len(B)
        assert n
        if n>3:
            hist["at least four"]+=1
            continue
        tight=N[N@B.sum(axis=0)==n*rhs]
        tight=tight[tight.any(axis=1)]
        dim,highest=affine_certificate(tuple(map(tuple,tight.tolist())))
        max_multiplier=max(highest,max_multiplier)
        assert dim==n-1
        hist[n,dim]+=1
        if n==3:
            x,z=B[1]-B[0],B[2]-B[0]
            assert any(x[i]*z[j]!=x[j]*z[i] for i,j in combinations(range(6),2))
            nr=int(((tight@safe_roots.T)==0).all(axis=0).sum())
            root_hist[nr]+=1
            assert nr>=3 or ((tight@safe.T)==0).all(axis=0).sum()>=3

print("Unimodular maximal simplices:",nsim,"feasible primitive ray checks:",ray_checks)
print("Direct linear-polytope counts and certified affine dimensions:",dict(hist))
print("Distinct positive-dependence certificates:",affine_certificate.cache_info().currsize,
      "largest integer multiplier:",max_multiplier)
print("2D seeds by number of globally safe root moves in their plane:",dict(root_hist))
```

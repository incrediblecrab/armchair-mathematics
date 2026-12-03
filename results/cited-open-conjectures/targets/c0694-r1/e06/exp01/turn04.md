```python
import os
for v in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[v]="1"
import itertools as it, math, importlib.util
from collections import Counter
import numpy as np
import scipy.linalg as la
from scipy.optimize import linprog
import sympy as sp

# Test the face p_(4,2)=0. All rows/columns of that type vanish.
# x_i is M[a,b]/p5 for two 5-cycles in ordered pair orbit i.
n=16
I=tuple(range(n))
def cyc(c):
    p=list(I)
    for i,j in zip(c,c[1:]+c[:1]): p[i]=j
    return tuple(p)
def cycles(p):
    z=set(); out=[]
    for i in I:
        if i not in z and p[i]!=i:
            c=[]; j=i
            while j not in z:
                z.add(j); c.append(j); j=p[j]
            out.append(tuple(c))
    return sorted(out,key=lambda c:(-len(c),c))
def diff(a,b):
    p=cyc(a); q=cyc(b); r=list(I)
    for i in I: r[p[i]]=q[i]
    return cycles(r)
def mk(h,k):
    d={}; reps=[]
    for j in range(min(h,k)+1):
        for pos in it.combinations(range(k),j):
            for lab in it.permutations(range(h),j):
                x=[h]*k
                for i,v in zip(pos,lab): x[i]=v
                x=tuple(x)
                if x in d: continue
                u=len(reps); itnew=iter(range(h,n))
                reps.append(tuple(next(itnew) if t==h else t for t in x))
                for s in range(h):
                    y=tuple(h if t==h else (t+s)%h for t in x)
                    for t in range(k): d[y[t:]+y[:t]]=u
    table=np.full((h+1)**k,-1,dtype=np.int32)
    for x,u in d.items():
        key=0
        for t in x: key=key*(h+1)+t
        table[key]=u
    return d,reps,table
data={(h,k):mk(h,k) for h in (4,5) for k in (4,5)}
def orb(a,b):
    f={v:i for i,v in enumerate(a)}
    return data[len(a),len(b)][0][tuple(f.get(v,len(a)) for v in b)]
a=tuple(range(5)); reps=data[5,5][1]; L=len(reps)
par=list(range(L+1)); Z=L
def root(i):
    while i!=par[i]:
        par[i]=par[par[i]]; i=par[i]
    return i
def join(i,j):
    i,j=root(i),root(j)
    par[max(i,j)]=min(i,j)
for i,b in enumerate(reps):
    join(i,orb(b,a))
    d=diff(a,b); shape=tuple(map(len,d))
    if shape in ((3,),(2,2),(4,2)): join(i,Z)
    if shape==(5,): join(i,orb(a[::-1],d[0]))
live=sorted(set(root(i) for i in range(L))-{root(Z)})
vid=np.array([live.index(root(i)) if root(i) in live else -1 for i in range(L)])
D=len(live); diag=vid[orb(a,a)]
def extensions(q):
    for j in range(4):
        for u in I:
            if u not in q: yield q[:j+1]+(u,)+q[j+1:]
E=[np.eye(D,dtype=int)[diag]]
for q in data[5,4][1]:
    row=np.zeros(D,dtype=int)
    for b in extensions(q):
        j=vid[orb(a,b)]
        if j>=0: row[j]+=1
    E.append(row)
E=np.array(E); rhs=np.ones(len(E))
p=1/48
print("solver availability",[(s,importlib.util.find_spec(s) is not None) for s in ("cvxpy","clarabel","scs","cvxopt","flint")])
print("5-only face: conditional variables, equations, rank",D,len(E),np.linalg.matrix_rank(E))
res=linprog(np.zeros(D),A_eq=E,b_eq=rhs,bounds=(0,1),method="highs")
print("linear constraints:",res.message,flush=True)
if not res.success: raise SystemExit

subsets=np.array(list(it.combinations(I,5)),dtype=np.int8)
orders=np.array([(0,)+s for s in it.permutations(range(1,5))])
B=subsets[:,orders].reshape(-1,5)
def orbits(a):
    h=len(a); f=np.full(n,h,dtype=np.int32); f[list(a)]=np.arange(h)
    code=np.zeros(len(B),dtype=np.int32)
    for j in range(5): code=code*(h+1)+f[B[:,j]]
    return data[h,5][2][code]
def block(h):
    pin=tuple(range(h)); bs=data[h,5][1]; qs=data[h,4][1]; d=len(bs)
    cls=orbits(pin); sizes=np.bincount(cls,minlength=d)
    G=np.zeros((d,d,D),np.int64)
    for i,b in enumerate(bs):
        ct=np.bincount(cls*L+orbits(b),minlength=d*L).reshape(d,L)
        for k,j in enumerate(vid):
            if j>=0: G[i,:,j]+=sizes[i]*ct[:,k]
    assert np.array_equal(G,G.transpose(1,0,2))
    inc=np.zeros((d,len(qs)),dtype=int)
    for i,b in enumerate(bs):
        for j in range(5): inc[i,orb(pin,b[:j]+b[j+1:])]+=1
    s=np.sqrt(sizes); N=la.null_space((s[:,None]*inc).T)
    R=np.array([N.T@(g/s[:,None]/s[None,:])@N for g in G.transpose(2,0,1)])
    const=N.T@np.outer(s,s)@N/48
    return G,sizes,R,const
blocks=[]
for h in (4,5):
    blk=block(h); blocks.append(blk)
    print("pin, orbit sums, complement dimension",h,len(blk[1]),len(blk[3]),flush=True)

# Minimize global squared deviation from independence subject to cover equalities.
# Then, if necessary, impose rationally reconstructible LP eigenvector cuts.
weights=np.bincount(vid[vid>=0],weights=blocks[1][1][vid>=0],minlength=D)
T=sp.Matrix(E); piv=list(T.rref()[1]); free=[j for j in range(D) if j not in piv]
ind=list(T.T.rref()[1])
A=E[ind]; w=np.sqrt(weights)
Aw=A/w
x=np.full(D,p)+la.lstsq(Aw,1-A@np.full(D,p))[0]/w
def exactify(x):
    vals=[sp.Rational(round(float(x[j])*10**9),10**9) for j in free]
    P=T.extract(ind,piv)
    fix=P.inv()*(sp.ones(len(ind),1)-T.extract(ind,free)*sp.Matrix(len(free),1,vals))
    out=[None]*D
    for j,v in zip(piv,fix): out[j]=v
    for j,v in zip(free,vals): out[j]=v
    return out
def verify(x):
    z=exactify(x); den=int(sp.ilcm(48,*[v.q for v in z]))
    zz=np.array([int(v*den) for v in z],dtype=object)
    if min(z)<0 or max(z)>1 or not np.all(E.astype(object)@zz==den):
        print("rational reconstruction violates scalar constraints",flush=True); return False
    for h,(G,s,R,c) in zip((4,5),blocks):
        # Integer centered sum Gram, divided rowwise by orbit size: similar
        # to a symmetric matrix, so det(tI+Q) has nonnegative coefficients
        # iff no negative eigenvalue occurs.
        U=(G//s[:,None,None]).astype(object)@zz-(den//48)*s[None,:].astype(object)
        P=sp.Matrix(U.tolist())
        co=(-P).charpoly().all_coeffs()
        print("exact pin",h,"nullity",sum(1 for _ in it.takewhile(lambda y:y==0,reversed(co))),
              "negative coefficients",sum(int(v<0) if v!=0 else 0 for v in map(int,co)),flush=True)
        if any(v<0 for v in co): return False
    print("EXACT FULL PSD 5-only face; conditional entries in live-orbit order:",
          [str(v) for v in z],flush=True); return True
if min(x)<-1e-10 or max(x)>1+1e-10: x=res.x
cuts=[]; limits=[]
for step in range(181):
    worst=[]; add=[]; lim=[]
    for G,s,R,c in blocks:
        e,V=la.eigh(np.einsum("i,ijk->jk",x,R)-c)
        worst.append(e[0])
        for j in np.flatnonzero(e<0.0001)[:8]:
            v=V[:,j]; add.append(-np.einsum("j,ijk,k->i",v,R,v))
            lim.append(-float(v@c@v)-0.00015)
    if step%20==0 or min(worst)>-1e-8:
        print("step, min pin4/pin5 eigenvalues",step,worst,flush=True)
    if min(worst)>-1e-8 and verify(x): break
    cuts.extend(add); limits.extend(lim)
    # Seek the point closest in weighted L-infinity distance to independence.
    H=np.eye(D)*np.sqrt(weights)[:,None]
    ub=np.vstack((np.c_[cuts,np.zeros(len(cuts))],np.c_[H,-np.ones(D)],np.c_[-H,-np.ones(D)]))
    b=np.r_[limits,np.sqrt(weights)*p,-np.sqrt(weights)*p]
    sol=linprog(np.r_[np.zeros(D),1.],A_ub=ub,b_ub=b,A_eq=np.c_[A,np.zeros(len(A))],
                b_eq=np.ones(len(A)),bounds=[(0,1)]*D+[(0,None)],method="highs")
    if not sol.success:
        print("cut search stopped (strict margin; NOT a certificate)",sol.message); break
    x=sol.x[:D]
```

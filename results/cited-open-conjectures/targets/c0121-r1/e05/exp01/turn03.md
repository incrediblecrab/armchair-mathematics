```python
from itertools import combinations, islice
from functools import cache
from collections import Counter, defaultdict
from math import comb, gcd, lcm
from fractions import Fraction
import numpy as np
from sympy import Matrix
from scipy.optimize import linprog

T=((0,2),(2,4),(4,7),(0,7),(2,7),(4,6),(7,9))
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def supports(T):
    n=len(T); m=n+3; Z=(0,)*n
    @cache
    def p(a,b):
        if (a,b) in T: return {tuple(int(t==(a,b)) for t in T):1}
        if b-a in (1,m-1): return {Z:1}
        t=next(t for t in T if cross(t,(a,b))); c,d=t; h=T.index(t)
        ans=Counter()
        for u,v in ((c,d),(d,c)):
            for x,i in p(*sorted((a,u))).items():
                for y,j in p(*sorted((b,v))).items():
                    s=list(add(x,y)); s[h]-=1; ans[tuple(s)]+=i*j
        return dict(ans)
    return {(a,b):p(a,b) for a,b in combinations(range(m),2) if 1<b-a<m-1}
def ints(x):
    v=[Fraction(float(i)).limit_denominator(100000) for i in x]
    h=lcm(*(i.denominator for i in v))
    return tuple(int(h*i) for i in v)
def expose(D,R):
    n=len(D[0])
    if not R: return (0,)*n
    sol=linprog(np.zeros(n),A_eq=D,b_eq=np.zeros(len(D)),A_ub=R,b_ub=-np.ones(len(R)),bounds=(None,None))
    if sol.success:
        w=ints(sol.x)
        assert all(dot(w,d)==0 for d in D) and all(dot(w,r)<0 for r in R)
        return w
    assert sol.status==2
    nr,nd=len(R),len(D)
    Q=np.block([[np.array(R).T,np.array(D).T],[np.ones((1,nr)),np.zeros((1,nd))]])
    sol=linprog(np.zeros(nr+nd),A_eq=Q,b_eq=[0]*n+[1],bounds=[(0,None)]*nr+[(None,None)]*nd)
    assert sol.success
    v=ints(sol.x)
    assert min(v[:nr])>=0 and sum(v[:nr])>0 and all(sum(k*r[i] for k,r in zip(v,R+D))==0 for i in range(n))
    return None

P=supports(T); E=defaultdict(list)
for arc,p in P.items():
    S=sorted(p); sums=Counter(add(x,y) for x,y in combinations(S,2))
    sums.update(add(x,x) for x in S)
    for x,y in combinations(S,2):
        if sums[add(x,y)]!=1: continue
        d=sub(y,x); R=[sub(s,x) for s in S if s not in (x,y)]
        if expose([d],R) is not None: E[d].append((arc,x,y,R))
ds=sorted(E); N=len(ds); piv=Matrix(ds).rref()[1]; r=len(piv)
A=np.array(ds,dtype=np.int64)[:,list(piv)]
print("directions, rank, two-point edges:",N,r,sum(map(len,E.values())),flush=True)
def rankidx(I):
    return sum(binoms[k][I[:,k]] for k in range(I.shape[1])) if I.shape[1] else np.zeros(len(I),dtype=np.int64)
binoms=[np.array([comb(i,k+1) for i in range(N)],dtype=np.int64) for k in range(r)]
def blocks(k):
    it=combinations(range(N),k)
    while t:=list(islice(it,8192)): yield np.asarray(t)
assert r*(r*int(abs(A).max())**2)**((r+1)//2)<2**62
W=np.ones((1,1),dtype=np.int64)
for k in range(1,r):
    rows=list(combinations(range(r),k)); prev={t:i for i,t in enumerate(combinations(range(r),k-1))}
    V=np.empty((comb(N,k),len(rows)),dtype=np.int64)
    for I in blocks(k):
        old=W[rankidx(I[:,:-1])]; a=A[I[:,-1]]; ix=rankidx(I)
        for h,R in enumerate(rows):
            V[ix,h]=sum((-1)**(k-1-i)*a[:,s]*old[:,prev[R[:i]+R[i+1:]]] for i,s in enumerate(R))
    W=V
W=W[:,::-1]*np.array([(-1)**h for h in range(r)])
js=(2,3,4); out={j:{} for j in js}; hist={j:Counter() for j in js}
for I in blocks(r):
    C=np.stack([(-1)**i*W[rankidx(np.delete(I,i,axis=1))] for i in range(r)],axis=1)
    det=(C[:,0]*A[I[:,0]]).sum(axis=1); keep=det!=0
    det,C,I=det[keep],C[keep],I[keep]
    for j in js:
        v=C[:,:,piv.index(j)]; h=np.gcd.reduce(abs(v),axis=1)
        assert np.all(h>0) and np.all(det%h==0)
        g=abs(det)//h
        hist[j].update(dict(zip(*(t.tolist() for t in np.unique(g,return_counts=True)))))
        for i in np.flatnonzero(g>=2):
            use=v[i]!=0; ids=tuple(I[i,use].tolist())
            if ids not in out[j]:
                k=tuple((int(np.sign(det[i]))*v[i,use]//h[i]).tolist())
                gap=int(g[i])
                assert gcd(*k)==1 and all(sum(c*ds[s][t] for s,c in zip(ids,k))==gap*(t==j) for t in range(len(T)))
                out[j][ids]=(gap,k)
for j in js:
    print("basis step histogram",T[j],sorted(hist[j].items()),"distinct nonunit circuits",
          sorted(Counter((len(ids),g) for ids,(g,k) in out[j].items()).items()),flush=True)
def assignments(ids,chosen=()):
    if not ids: yield chosen; return
    for z in E[ds[ids[0]]]:
        if all(z[0]!=b[0] and not cross(z[0],b[0]) for b in chosen):
            yield from assignments(ids[1:],chosen+(z,))
for j in js:
    compatible=trials=0
    for ids,(gap,k) in out[j].items():
        first=True
        for zs in assignments(ids):
            compatible+=int(first); first=False; trials+=1
            R=list(set(row for z in zs for row in z[3]))
            w=expose([ds[i] for i in ids],R)
            if w is None: continue
            assert w[j]==0
            endpoints=[]
            for sign in (-1,1):
                alpha=tuple(sum(abs(c)*z[1+(sign*c>0)][t] for c,z in zip(k,zs)) for t in range(len(T)))
                coef=1
                for c,z in zip(k,zs): coef*=P[z[0]][z[1+(sign*c>0)]]**abs(c)
                endpoints.append((alpha,coef))
            print("WITNESS",T,j,[(z[0],abs(c),z[1],z[2]) for c,z in zip(k,zs)],"w",w,"endpoints",endpoints)
            raise SystemExit
    print("no common exposure",T[j],"compatible circuits",compatible,"compatible edge selections",trials,flush=True)
```

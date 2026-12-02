```python
import itertools as it, math, time, hashlib
from collections import Counter
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

start=time.monotonic()
V=[(i,j) for i in range(9) for j in range(9-i)]
vi={p:k for k,p in enumerate(V)}
I=[p for p in V if min(*p,8-sum(p))>0]
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
H=[]
for i,j in V:
    for k in range(3):
        q,r,s=[(i+D[l%6][0],j+D[l%6][1]) for l in (k,k-1,k+1)]
        if all(z in vi for z in (q,r,s)):
            h=[0]*45
            for z,c in (((i,j),1),(q,1),(r,-1),(s,-1)): h[vi[z]]=c
            H.append(h)
H=np.array(H,dtype=np.int64)
A=H[:,[vi[p] for p in I]]
assert A.shape==(84,21)

def tableaux(a,b,c,cap):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return []
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    ids={p:j for j,p in enumerate(cells)}
    top=[ids.get((i-1,j),-1) for i,j in cells]
    right=[ids.get((i,j+1),-1) for i,j in cells]
    val=[0]*len(cells); used=[0]*len(b); out=[]
    def visit(h):
        if h==len(cells):
            out.append(tuple(val)); return
        i,j=cells[h]
        hi=min(i,val[right[h]] if right[h]>=0 else i)
        for v in range(val[top[h]]+1 if top[h]>=0 else 0,hi+1):
            if used[v]==b[v] or (v and used[v]>=used[v-1]): continue
            used[v]+=1; val[h]=v; visit(h+1); used[v]-=1
            if len(out)>=cap: return
    visit(0)
    return out

cf=[]
for r in range(1,8):
    ss=list(it.combinations(range(8),r))
    sh=[tuple(x-i for i,x in reversed(list(enumerate(s)))) for s in ss]
    by={}
    for i,a in enumerate(sh): by.setdefault(sum(a),[]).append(i)
    for i,a in enumerate(sh):
        for j in range(i,len(ss)):
            for h in by.get(sum(a)+sum(sh[j]),()):
                if len(tableaux(a,sh[j],sh[h],2))!=1: continue
                z=tuple(7-u for u in reversed(ss[h]))
                cf.append((r,ss[i],ss[j],z))
                if i!=j: cf.append((r,ss[j],ss[i],z))
assert len(cf)==8499
G=np.array([[m>>j&1 for j in range(7)] for m in range(128)],dtype=np.int16)
T=[G@np.array([[8*sum(h<=k for h in row[j])-row[0]*(k+1)
                  for row in cf] for k in range(7)],dtype=np.int16) for j in (1,2,3)]
part=[tuple(int(sum(g[i:])) for i in range(8)) for g in G]
area=list(map(sum,part))
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def parts(t):
    x,y,z=t
    sa=area[x]+area[y]+area[z]
    assert sa%8==0
    return part[x],part[y],tuple(sa//8-v for v in reversed(part[z]))
def multiple(t,m): return tuple(tuple(m*v for v in p) for p in t)
def heights(t,w):
    a,b,c=t
    N=np.zeros((8,8),dtype=np.int64); h=0
    for i in range(8):
        for u in w[h:h+c[i]-a[i]]: N[i,u]+=1
        h+=c[i]-a[i]
    S=np.pad(N.cumsum(axis=0).cumsum(axis=1),((1,0),(1,0)))
    L=np.r_[0,np.cumsum(a)]
    v=np.array([L[i+j]+S[i+j,j] for i,j in V])
    assert np.min(H@v)>=0
    return v
def rank(X):
    if not len(X): return 0
    p=1009; M=X.copy()%p; piv=[]; n=M.shape[1]
    for j in range(n):
        k=len(piv); nz=np.flatnonzero(M[k:,j])
        if not len(nz): continue
        i=k+int(nz[0]); M[[i,k]]=M[[k,i]]
        w=M[k]*pow(int(M[k,j]),-1,p)%p
        M=(M-M[:,j,None]*w)%p; M[k]=w; piv.append(j)
    free=sorted(set(range(n))-set(piv))
    Z=np.zeros((n,len(free)),dtype=np.int64); Z[free,range(len(free))]=1
    Z[piv,:]=-M[:len(piv),free]; Z=(Z+p//2)%p-p//2
    if not (X@Z).any(): return len(piv)
    from sympy.polys.matrices import DomainMatrix
    from sympy import ZZ
    return DomainMatrix.from_list(X.tolist(),ZZ).rank()
def rat(x):
    for q in (1,2,3,4,6,12,24,60,120):
        z=np.rint(q*x)
        if np.max(abs(q*x-z),initial=0)<1e-7: return z.astype(np.int64)
    from fractions import Fraction
    w=[Fraction(float(y)).limit_denominator(10000) for y in x]
    q=math.lcm(*(y.denominator for y in w))
    return np.array([int(y*q) for y in w],dtype=object)
@lru_cache(maxsize=50000)
def tangent(active):
    Z=A[list(active)]; k=len(Z)
    ell=21-rank(Z)
    if not k: return 21,21
    lp=linprog(np.r_[np.zeros(21),-np.ones(k)],A_ub=np.c_[-Z,np.eye(k)],
               b_ub=np.zeros(k),bounds=[(None,None)]*21+[(0,1)]*k,method='highs')
    assert lp.success
    v=rat(lp.x[:21]); y=rat(-lp.ineqlin.marginals)
    w=Z@v
    assert min(w)>=0 and min(y)>=0 and not (y@Z).any() and np.all((w>0)!=(y>0))
    return 21-rank(Z[y>0]),ell
def certificate(t,W,m=1):
    p=multiple(t,m)
    X=np.array([heights(p,w) for w in W])
    S=X@H.T
    sides=tuple(sorted({tangent(tuple(map(int,np.flatnonzero(s==0)))) for s in S}))
    d=sides[0][0]; assert all(g==d for g,l in sides)
    ell=[21-rank(A[s==0]) for s in S]
    return X,d,ell
def word(w): return ''.join(str(v+1) for v in w)

qual=[]; hist=Counter(); n=0; strict3=Counter(); digest=hashlib.sha256()
for a in range(128):
    for b in range(a,128):
        ab=T[0][a]+T[1][b]
        for c in range(b,128):
            t=(a,b,c)
            if t>tuple(sorted(rev[z] for z in t)) or sum(area[z] for z in t)%8: continue
            vals=ab+T[2][c]
            mn=int(vals.min())
            if mn<0: continue
            assert np.all(vals%8==0)
            strict=mn>0
            x,y,z=sorted(t,key=lambda z:(area[z],z))
            p=parts((y,x,z))
            W=tableaux(*p,10); num=len(W)
            assert num>0
            hist[strict,num]+=1; n+=1
            if num==3:
                X,d,ell=certificate(p,W)
                aff=rank(X[1:]-X[0])
                # Count the entire doubled fiber independently by the LR rule.
                two=len(tableaux(*multiple(p,2),100))
                assert two<100
                key=(strict,d,max(ell),aff,two); strict3[key]+=1
                digest.update(repr((t,key)).encode())
                if (d>=3 or max(ell)>=2 or two not in (5,6)):
                    print("CANDIDATE",p,"words",list(map(word,W)),"key",key,flush=True)
            elif strict and 4<=num<=9:
                qual.append((num,sum(map(sum,p)),t,p,W))
print("all effective binary-gap orbits",n,"(Horn strict, LR count capped at 10)",sorted(hist.items()),
      "all coefficient-three: (strict,span,max lineality,integer affine dim,F2)",
      sorted(strict3.items()),"digest",digest.hexdigest(),"seconds",round(time.monotonic()-start,1),flush=True)

# Look for a sharp four-hive bound and for fractional vertices, separately.
# At a doubled hive with an odd height, 21 independent tight rhombi
# certify its half is a nonintegral vertex of the original fiber.
near=Counter(); shown=set(); checked=0
for num,sz,mask,p,W in sorted(qual):
    if time.monotonic()-start>252: break
    X,d,ell=certificate(p,W)
    if d<3: continue
    Q=tableaux(*multiple(p,2),150)
    assert len(Q)<150
    fractional=None
    for w in Q:
        v=heights(multiple(p,2),w)
        if np.any(v%2) and rank(A[H@v==0])==21:
            fractional=(w,v); break
    key=(num,d,fractional is not None)
    near[key]+=1; checked+=1
    if key not in shown and (num==4 or fractional is not None) and len(shown)<9:
        shown.add(key)
        print("strict near miss",key,"mask",mask,"triple",p,"base words",list(map(word,W)),
              "integer affine rank",rank(X[1:]-X[0]),"doubled count",len(Q),
              "half-integral vertex doubled word",word(fractional[0]) if fractional else None,
              "its doubled interior heights",
              [int(fractional[1][vi[z]]) for z in I] if fractional else None,flush=True)
print("strict near-miss fibers checked with d>=3",checked,
      "(base count,dimension,found half-integral vertex)",sorted(near.items()),
      "seconds",round(time.monotonic()-start,1))
```

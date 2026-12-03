```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import lcm
import time
import numpy as np
import sympy as sp
from scipy.optimize import linprog

start = time.monotonic()
n = 7

def lr(a,b,c,cap=4):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return 0
    cells = [(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    used,tab = [0]*len(b),{}
    def go(t,limit):
        if t==len(cells):
            return 1
        i,j=cells[t]
        count=0
        for k in range(tab.get((i-1,j),-1)+1,min(i,tab.get((i,j+1),len(b)-1))+1):
            if used[k]==b[k] or (k and used[k]==used[k-1]):
                continue
            used[k]+=1
            tab[i,j]=k
            count+=go(t+1,limit-count)
            del tab[i,j]
            used[k]-=1
            if count==limit:
                break
        return count
    return go(0,cap)

def horns():
    rows=[]
    for r in range(1,n):
        sets=list(combinations(range(n),r))
        p={I:tuple(reversed([u-i for i,u in enumerate(I)])) for I in sets}
        coef={I:tuple(n*sum(u<k for u in I)-r*k for k in range(1,n)) for I in sets}
        for I,J,K in product(sets,repeat=3):
            if sum(p[I])+sum(p[J])==sum(p[K]) and lr(p[I],p[J],p[K],2)==1:
                T=tuple(n-1-u for u in reversed(K))
                rows.append(coef[I]+coef[J]+coef[T])
    return np.array(rows,dtype=np.int16)

F=horns()
assert len(F)==2042
size=np.tile(np.arange(1,n),3)
def weights(g):
    a,b,h=[tuple(np.cumsum(np.append(row,0)[::-1])[::-1].tolist())
           for row in g.reshape(3,6)]
    total=sum(a)+sum(b)+sum(h)
    assert total%7==0
    return a,b,tuple(total//7-v for v in reversed(h))

sites=[(u,v) for u in range(8) for v in range(8-u)]
ix={p:i for i,p in enumerate(sites)}
inside=[ix[u,v] for u,v in sites if min(u,v,7-u-v)>0]
rh=[]
for (du,dv),(eu,ev) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for u,v in sites:
        Q=[(u+du,v+dv),(u+eu,v+ev),(u,v),(u+du+eu,v+dv+ev)]
        if all(p in ix for p in Q):
            rh.append([ix[p] for p in Q])
rh=np.array(rh)
def slack(h):
    return h[rh[:,0]]+h[rh[:,1]]-h[rh[:,2]]-h[rh[:,3]]
A=slack(np.eye(len(sites),dtype=np.int64)[:,inside])
def boundary(w):
    a,b,c=w
    h=np.zeros(len(sites),dtype=np.int64)
    for k in range(8):
        h[ix[k,0]]=sum(a[:k])
        h[ix[0,k]]=sum(c[:k])
        h[ix[7-k,k]]=sum(a)+sum(b[:k])
    return slack(h)

def integral_vector(f):
    v=[Fraction(float(x)).limit_denominator(100000) for x in f]
    D=lcm(*(x.denominator for x in v))
    return np.array([int(x*D) for x in v],dtype=np.int64),D

def affine_hull(B):
    # Homogenize the whole fiber. Maximizing sum(z) with 0<=z<=1 gives
    # z=1 simultaneously on every rhombus that can have positive slack.
    # HiGHS only proposes certificates; both sides are checked over Z.
    m,p=A.shape
    res=linprog(np.r_[np.zeros(p+1),-np.ones(m)],
                A_ub=np.column_stack((-A,-B,np.eye(m))),b_ub=np.zeros(m),
                bounds=[(None,None)]*p+[(1,None)]+[(0,1)]*m,method='highs')
    assert res.success,res.message
    v,D=integral_vector(res.x[:p+1])
    dual,_=integral_vector(-res.ineqlin.marginals)
    s=A@v[:p]+B*v[p]
    assert v[p]>=D and min(s)>=0 and min(dual)>=0
    assert not (dual@A).any() and dual@B==0
    T=np.flatnonzero(s==0)
    assert (dual[T]>0).all() and (dual[s>0]==0).all()
    M=sp.Matrix(A[T].tolist()) if len(T) else sp.zeros(0,p)
    piv=list(M.rref()[1])
    rows=T[list(M.T.rref()[1])].astype(int)
    free=[j for j in range(p) if j not in piv]
    P=np.zeros((p,len(free)),dtype=np.int64)
    if piv:
        K=sp.Matrix(A[np.ix_(rows,piv)].tolist()).inv()
        D=lcm(*(int(x.q) for x in K))
        K=np.array(K*D,dtype=np.int64)
        P[piv,:]=-K@A[np.ix_(rows,free)]
    else:
        D,K=1,np.zeros((0,0),dtype=np.int64)
    P[free,:]=D*np.eye(len(free),dtype=np.int64)
    return dual,T,rows,piv,K,D,P

@lru_cache(maxsize=512)
def bases(normals):
    M=np.array(normals,dtype=np.int64)
    d=M.shape[1]
    inds=np.array(list(combinations(range(len(M)),d)))
    rows=M[inds].transpose(1,0,2)
    if d==3:
        x,y,z=rows
        adj=np.stack((np.cross(y,z),np.cross(z,x),np.cross(x,y)),axis=1)
    else:
        assert d==2,d
        x,y=rows
        adj=np.stack((np.stack((y[:,1],-y[:,0]),axis=1),
                      np.stack((-x[:,1],x[:,0]),axis=1)),axis=1)
    det=(rows[0]*adj[:,0,:]).sum(axis=1)
    ok=det!=0
    return inds[ok],adj[ok]*np.sign(det[ok])[:,None,None],abs(det[ok])

def fiber(B,atlas):
    dual,T,rows,piv,K,D,P=atlas
    assert dual@B==0
    C=np.zeros(A.shape[1],dtype=np.int64)
    C[piv]=-K@B[rows]
    R,b=A@P,D*B+A@C
    assert not R[T].any() and not b[T].any()
    M,ixs=np.unique(R,axis=0,return_inverse=True)
    rhs=np.full(len(M),2**50,dtype=np.int64)
    np.minimum.at(rhs,ixs.ravel(),b)
    inds,adj,den=bases(tuple(map(tuple,M.tolist())))
    num=(-rhs[inds,None]*adj).sum(axis=1)
    ok=(num@M.T+den[:,None]*rhs>=0).all(axis=1)
    num,den=num[ok],den[ok]
    assert len(den)
    # Exact LP minima/maxima certify the enumeration box. The positive
    # slack union certifies attainability of the entire affine hull.
    movable=(num@R.T+den[:,None]*b>0).any(axis=0)
    assert np.array_equal(np.flatnonzero(~movable),T)
    lo=(-((-num)//den[:,None])).min(axis=0)
    hi=(num//den[:,None]).max(axis=0)
    pts,inter=[],[]
    for z in product(*(range(int(i),int(j)+1) for i,j in zip(lo,hi))):
        h=C+P@z
        if (h%D).any():
            continue
        h=h//D
        s=A@h+B
        if min(s)<0:
            continue
        pts.append(tuple(h.tolist()))
        if (s[movable]>0).all():
            inter.append(pts[-1])
        if len(pts)==4:
            break
    verts=[]
    if len(pts)==3 and (P.shape[1]>=3 or inter):
        dif=[]
        for u,t in zip(num,den):
            if verts:
                delta=(u*den[0]-num[0]*t).tolist()
                if sp.Matrix(dif+[delta]).rank()==len(dif):
                    continue
                dif.append(delta)
            verts.append((int(t*D),tuple((t*C+P@u).tolist())))
            if len(verts)==1+P.shape[1]:
                break
        assert len(verts)==1+P.shape[1]
    return pts,inter,verts

def cost(m):
    cuts=[0]+[k for k in range(1,7) if m>>(k-1)&1]+[7]
    return sum((j-i)*(j-i-1)//2 for i,j in zip(cuts,cuts[1:]))
def dualmask(m):
    return int(f'{m:06b}'[::-1],2)
def faces(d):
    return [p for p in combinations_with_replacement(range(1,64),3)
            if sum(map(cost,p))==15-d and p<=tuple(sorted(map(dualmask,p)))]

@lru_cache(None)
def gap_vectors(k,e):
    boosts=list(combinations_with_replacement(range(k),e))
    X=np.ones((k,len(boosts)),dtype=np.int16)
    for j,boost in enumerate(boosts):
        for i in boost:
            X[i,j]+=1
    return X

def sieve(d,emax,deadline):
    stats,hist=Counter(),Counter()
    examples=[]
    hit=None
    patterns=faces(d)
    for pat in patterns:
        if time.monotonic()>deadline or hit:
            break
        pos=[6*i+k for i,m in enumerate(pat) for k in range(6) if m>>k&1]
        Q=np.ascontiguousarray(F[:,pos])
        anchors=[]
        atlas=None
        for e in range(emax+1):
            X=gap_vectors(len(pos),e)
            X=X[:,size[pos]@X%7==0]
            if not X.size:
                continue
            S=Q@X
            for j in np.flatnonzero(S.min(axis=0)>0):
                stats['strict']+=1
                x,s=X[:,j],S[:,j]
                if any((x>=y).all() and (s>=t).all() for y,t in anchors):
                    stats['translated']+=1
                    continue
                g=np.zeros(18,dtype=int)
                g[pos]=x
                w=weights(g)
                B=boundary(w)
                if atlas is None:
                    atlas=affine_hull(B)
                    stats['active_patterns']+=1
                    actual=atlas[-1].shape[1]
                    assert actual==d,(pat,w,d,actual)
                pts,inter,verts=fiber(B,atlas)
                hist[len(pts),bool(inter) if len(pts)<4 else None]+=1
                if len(examples)<1 or len(pts)==3 and not any(len(q[2])==3 for q in examples):
                    assert len(pts)==lr(*w,cap=4)
                    examples.append((pat,w,pts,inter))
                if len(pts)==4:
                    anchors.append((x.copy(),s.copy()))
                elif len(pts)==3 and (d==3 or inter):
                    assert lr(*w,cap=4)==3
                    hit=(pat,w,pts,verts,inter)
                    break
            if hit:
                break
        stats['patterns_processed']+=1
    print('target',d,'extra gap budget',emax,'of',len(patterns),'patterns:',
          dict(stats),'hist (capped count, interior if exhaustive)',dict(hist),
          'examples',examples,'counterexample',hit,'elapsed',round(time.monotonic()-start,1),flush=True)
    return hit

w=((3,3,3,0,0,0,0),(4,3,3,2,1,0,0),(6,5,4,3,2,1,1))
B=boundary(w)
atlas=affine_hull(B)
print('previous failing example: certified dimension',atlas[-1].shape[1],
      'forced tight rhombi',atlas[1].tolist(),'tableaux capped at four',lr(*w),flush=True)
pts,_,_=fiber(B,atlas)
assert len(pts)==lr(*w)
if not sieve(3,3,start+167):
    sieve(2,3,start+278)
```

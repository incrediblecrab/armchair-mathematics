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

start=time.monotonic()
def lr(a,b,c):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    used,tab=[0]*len(b),{}
    def rec(t,left):
        if t==len(cells):
            return 1
        i,j=cells[t]
        count=0
        for k in range(tab.get((i-1,j),-1)+1,min(i,tab.get((i,j+1),len(b)-1))+1):
            if used[k]==b[k] or (k and used[k]==used[k-1]):
                continue
            used[k]+=1
            tab[i,j]=k
            count+=rec(t+1,left-count)
            used[k]-=1
            del tab[i,j]
            if count==left:
                break
        return count
    return rec(0,2)

def horns():
    R=[]
    for r in range(1,7):
        S=list(combinations(range(7),r))
        p={I:tuple(reversed([u-i for i,u in enumerate(I)])) for I in S}
        h={I:tuple(7*sum(i<k for i in I)-r*k for k in range(1,7)) for I in S}
        for I,J,K in product(S,repeat=3):
            if sum(p[I])+sum(p[J])==sum(p[K]) and lr(p[I],p[J],p[K])==1:
                R.append(h[I]+h[J]+h[tuple(6-i for i in reversed(K))])
    return np.array(R,dtype=np.int64)
F=horns()
assert len(F)==2042
def cost(m):
    t=[0]+[k for k in range(1,7) if m>>(k-1)&1]+[7]
    return sum((b-a)*(b-a-1)//2 for a,b in zip(t,t[1:]))
def dual(m):
    return int(f'{m:06b}'[::-1],2)
patterns=[p for p in combinations_with_replacement(range(1,64),3)
          if sum(map(cost,p))==12 and p<=tuple(sorted(map(dual,p)))]

def rat(x):
    v=[Fraction(float(t)).limit_denominator(100000) for t in x]
    q=lcm(*(t.denominator for t in v))
    assert q<10**8
    return np.array([int(t*q) for t in v],dtype=np.int64),q
def uq(X):
    X=np.ascontiguousarray(X)
    return X[np.unique(X.view(np.dtype((np.void,X.dtype.itemsize*X.shape[1]))),
                       return_index=True)[1]]
def primitive(M):
    M=M[M.any(axis=1)]
    return uq(M//np.gcd.reduce(abs(M),axis=1)[:,None])

def interior(M,need_point):
    # All ordinary gaps are strictly positive. A nonpositive row, or two
    # rows with nonpositive sum, supplies an exact Gordan obstruction.
    k=M.shape[1]
    if (M.max(axis=1)<=0).any():
        return None
    M=primitive(M[M.min(axis=1)<0])
    if not len(M) or M.sum(axis=1).min()>0:
        return np.ones(k,dtype=np.int64)
    if not need_point and ((M[:,None,:]+M[None,:,:]).max(axis=2)<=0).any():
        return None
    M=np.vstack((M,np.eye(k,dtype=np.int64)))
    # One always-feasible phase-I solve gives either an interior point or
    # the dual certificate. No numerical infeasibility decision is used.
    res=linprog(np.r_[np.zeros(k),1],A_ub=-np.column_stack((M,np.ones(len(M)))),
                b_ub=-np.ones(len(M)),bounds=[(None,None)]*k+[(0,None)],method='highs')
    assert res.success
    if res.fun>0.5:
        y,_=rat(-res.ineqlin.marginals)
        assert y.min()>=0 and y.max()>0 and not (y@M).any()
        return None
    x,q=rat(res.x[:k])
    assert (M@x>=q).all()
    return x

sites=[(i,j) for i in range(8) for j in range(8-i)]
ix={a:i for i,a in enumerate(sites)}
inside=[ix[i,j] for i,j in sites if min(i,j,7-i-j)>0]
rh=[]
for (u,v),(s,t) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for i,j in sites:
        Q=[(i+u,j+v),(i+s,j+t),(i,j),(i+u+s,j+v+t)]
        if all(a in ix for a in Q):
            rh.append([ix[a] for a in Q])
rh=np.array(rh)
def slack(h):
    return h[rh[:,0]]+h[rh[:,1]]-h[rh[:,2]]-h[rh[:,3]]
A=slack(np.eye(len(sites),dtype=np.int64)[:,inside])
def boundary(g):
    a,b,h=[tuple(np.cumsum(np.r_[r,0][::-1])[::-1].tolist()) for r in g.reshape(3,6)]
    t=sum(a)+sum(b)+sum(h)
    assert t%7==0
    c=tuple(t//7-i for i in reversed(h))
    h=np.zeros(len(sites),dtype=np.int64)
    for k in range(8):
        h[ix[k,0]]=sum(a[:k])
        h[ix[0,k]]=sum(c[:k])
        h[ix[7-k,k]]=sum(a)+sum(b[:k])
    return (a,b,c),slack(h)
Bfull=np.stack([boundary(r)[1] for r in 7*np.eye(18,dtype=np.int64)],axis=1)
def atlas(B0,x):
    B=B0@x
    m,p=A.shape
    sol=linprog(np.r_[np.zeros(p+1),-np.ones(m)],
                A_ub=np.column_stack((-A,-B,np.eye(m))),b_ub=np.zeros(m),
                bounds=[(None,None)]*p+[(1,None)]+[(0,1)]*m,method='highs')
    assert sol.success
    v,q=rat(sol.x[:p+1])
    y,_=rat(-sol.ineqlin.marginals)
    s=A@v[:p]+B*v[p]
    assert v[p]>=q and s.min()>=0 and y.min()>=0
    assert not (y@A).any() and not (y@B0).any() and np.array_equal(y>0,s==0)
    T=np.flatnonzero(s==0)
    E=sp.Matrix(A[T].tolist())
    rows=T[list(E.T.rref()[1])]
    piv=list(E.rref()[1])
    free=[j for j in range(15) if j not in piv]
    assert len(free)==3
    K=sp.Matrix(A[np.ix_(rows,piv)].tolist()).inv()
    D=lcm(*(int(x.q) for x in K))
    K=np.array(K*D,dtype=np.int64)
    P=np.zeros((15,3),dtype=np.int64)
    C=np.zeros((15,len(x)),dtype=np.int64)
    P[piv]=-K@A[np.ix_(rows,free)]
    P[free]=D*np.eye(3,dtype=np.int64)
    C[piv]=-K@B0[rows]
    R,b=A@P,A@C+D*B0
    assert not R[T].any() and not b[T].any()
    return D,P,C,R,b,free

def maps(D,P,C,R,b,L):
    Q=uq(np.column_stack((R,b)))
    R,b=Q[:,:3],Q[:,3:]
    I=np.array(list(combinations(np.flatnonzero(R.any(axis=1)),3)))
    x,y,z=R[I].transpose(1,0,2)
    adj=np.stack((np.cross(y,z),np.cross(z,x),np.cross(x,y)),axis=2)
    det=(x*adj[:,:,0]).sum(axis=1)
    ok=det!=0
    den=abs(det[ok])
    num=-(adj[ok]@b[I[ok]])*np.sign(det[ok])[:,None,None]
    V=(den[:,None,None]*C+P@num)@L
    denom=7*D*den
    suspect=(V%denom[:,None,None]).any(axis=(1,2))
    den,num,V,denom=den[suspect],num[suspect],V[suspect],denom[suspect]
    W=R@num+den[:,None,None]*b
    best=~((W.max(axis=2)<=0)&W.any(axis=2)).any(axis=1)
    seen=set()
    for i in np.flatnonzero(best):
        g=int(np.gcd.reduce(np.r_[denom[i],V[i].ravel()]))
        t,V0=int(denom[i])//g,V[i]//g
        key=t,V0.tobytes()
        if key in seen:
            continue
        seen.add(key)
        U=W[i]
        U=U[U.any(axis=1)]
        if interior(U,False) is not None:
            yield V0,t

def residues(V,t):
    gens=uq(V.T%t)
    a=np.zeros(15,dtype=np.int64)
    todo,seen=[a],{a.tobytes()}
    while todo:
        r=todo.pop()
        for v in gens:
            b=(r+v)%t
            if b.tobytes() not in seen:
                seen.add(b.tobytes())
                todo.append(b)
        if r.any():
            yield r

offsets=np.array(list(product(range(-3,4),repeat=3)),dtype=np.int64)
def cover(V,t,r,H,Bz,P,D,free,stats):
    W=A@V+t*Bz
    low0=(A@r)%t
    dx=(offsets*t-r[free])@P.T
    dx=dx[((dx%D)==0).all(axis=1)]//D
    dx=dx[((dx+r)%t==0).all(axis=1)]
    req=np.maximum(-dx@A.T,0)
    stack=[(low0,np.full(len(W),-1,dtype=np.int64))]
    nodes=0
    while stack:
        nodes+=1
        if nodes>80:
            return False
        low,hi=stack.pop()
        j=np.flatnonzero(hi>=0)
        E=np.vstack((H,W,-W[j]))
        f=np.r_[np.ones(len(H),dtype=np.int64),low,-hi[j]]
        nz=E.any(axis=1)
        if (f[~nz]>0).any():
            stats['empty_leaf']+=1
            continue
        E,f=E[nz],f[nz]
        div=np.gcd.reduce(abs(E),axis=1)
        E,f=E//div[:,None],-((-f)//div)
        p=E.shape[1]
        sol=linprog(np.r_[np.zeros(p),1],A_ub=-np.column_stack((E,np.ones(len(E)))),
                    b_ub=-f,bounds=[(None,None)]*p+[(0,None)],method='highs')
        assert sol.success
        if sol.fun>1e-8:
            y,_=rat(-sol.ineqlin.marginals)
            assert y.min()>=0 and not (y@E).any() and y@f>0
            stats['empty_leaf']+=1
            continue
        avail=((hi<0)|(req<=hi)).all(axis=1)
        low=low.copy()
        for i in np.flatnonzero((req[avail]>low).any(axis=0)):
            if ((req<=low).all(axis=1)).sum()>=4:
                break
            sol=linprog(W[i],A_ub=-E,b_ub=-f,bounds=(None,None),method='highs')
            if not sol.success:
                break
            y,q=rat(-sol.ineqlin.marginals)
            assert y.min()>=0 and np.array_equal(y@E,q*W[i])
            v=int(y@f)-q*int(low0[i])
            low[i]=max(low[i],int(low0[i])+t*(-((-v)//(q*t))))
        if ((req<=low).all(axis=1)).sum()>=4:
            stats['four_translation_leaf']+=1
            continue
        if ((hi>=0)&(low>hi)).any():
            stats['empty_leaf']+=1
            continue
        if avail.sum()<4:
            return False
        miss=np.maximum(req[avail]-low,0)
        miss=miss[miss.any(axis=1)]
        best=miss[np.argmin((miss>0).sum(axis=1)*1000+miss.sum(axis=1))]
        i=int(np.flatnonzero(best)[0])
        u=int(low[i])+t*((int(best[i])+t-1)//t)
        assert hi[i]<0 or u<=hi[i]
        hi1=hi.copy()
        hi1[i]=u-t
        lo1=low.copy()
        lo1[i]=u
        stack.extend([(lo1,hi),(low,hi1)])
    return True

stats=Counter()
frac=[]
opened=[]
for idx,pat in enumerate(patterns):
    if time.monotonic()-start>276:
        break
    pos=[6*i+j for i,m in enumerate(pat) for j in range(6) if m>>j&1]
    k=len(pos)
    G=F[:,pos]
    x=interior(G,True)
    if x is None:
        stats['strict_impossible']+=1
        continue
    size=np.array([i%6+1 for i in pos])
    L=np.eye(k,dtype=np.int64)
    L[0,0]=7
    L[0,1:]=(-size[1:]*pow(int(size[0]),-1,7))%7
    B0=Bfull[:,pos]
    assert not ((B0@L)%7).any()
    Bz=(B0@L)//7
    D,P,C,R,b,free=atlas(B0,x)
    H=None
    ok=True
    for V,t in maps(D,P,C,R,b,L):
        if H is None:
            # First fractional basis map with a full-dimensional chamber.
            # Nongeneric vertices are limits of generically exposed vertices;
            # below, certify these maps on their CLOSED chambers.
            small=[]
            G=primitive(G)
            for v in G[G.sum(axis=1).argsort()]:
                if v.min()>=0 or any((u<=v).all() for u in small):
                    continue
                small.append(v)
            H=primitive(np.vstack([np.eye(k,dtype=np.int64)]+small)@L)
            frac.append(pat)
        stats['generic_fractional_maps']+=1
        for r in residues(V,t):
            if cover(V,t,r,H,Bz,P,D,free,stats):
                stats['certified_nonintegral_residues']+=1
            else:
                ok=False
                opened.append((pat,t,tuple(r.tolist())))
    stats['integral_faces' if H is None else 'all_residues_covered_faces' if ok else 'open_faces']+=1
    if (idx+1)%300==0:
        print('through',idx+1,pat,dict(stats),'seconds',round(time.monotonic()-start,1),flush=True)
done=sum(stats[j] for j in ('strict_impossible','integral_faces','all_residues_covered_faces','open_faces'))
print('Completed',done,'of',len(patterns),'next pattern',patterns[done:done+1],
      'statistics',dict(stats),'fractional patterns',frac,'uncertified residues',opened,
      'elapsed',round(time.monotonic()-start,1),flush=True)
```

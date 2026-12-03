```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from fractions import Fraction
from math import lcm
import time
import numpy as np
import sympy as sp
from scipy.optimize import linprog

start = time.monotonic()

def lr(a,b,c,cap=2):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    idx={v:i for i,v in enumerate(cells)}
    top=[idx.get((i-1,j),-1) for i,j in cells]
    right=[idx.get((i,j+1),-1) for i,j in cells]
    word=[0]*len(cells)
    used=[0]*len(b)
    def rec(t,left):
        if t==len(cells):
            return 1
        lo=1+word[top[t]] if top[t]>=0 else 0
        hi=min(cells[t][0],word[right[t]] if right[t]>=0 else len(b)-1)
        ans=0
        for k in range(lo,hi+1):
            if used[k]==b[k] or (k and used[k]>=used[k-1]):
                continue
            used[k]+=1
            word[t]=k
            ans+=rec(t+1,left-ans)
            used[k]-=1
            if ans==left:
                break
        return ans
    return rec(0,cap)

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
def patterns(d):
    return [p for p in combinations_with_replacement(range(1,64),3)
            if sum(map(cost,p))==15-d and p<=tuple(sorted(map(dual,p)))]

def rat(x):
    v=[Fraction(float(t)).limit_denominator(100000) for t in x]
    q=lcm(*(t.denominator for t in v))
    assert q<10**8
    return np.array([int(t*q) for t in v],dtype=np.int64),q
def uq(M):
    M=np.ascontiguousarray(M)
    return M[np.unique(M.view(np.dtype((np.void,M.itemsize*M.shape[1]))),
                       return_index=True)[1]]
def primitive(M):
    M=M[M.any(axis=1)]
    return uq(M//np.gcd.reduce(abs(M),axis=1)[:,None])
def interior(M,quick):
    k=M.shape[1]
    if len(M) and (M.max(axis=1)<=0).any():
        return None
    M=primitive(M[M.min(axis=1)<0])
    if not len(M) or M.sum(axis=1).min()>0:
        return np.ones(k,dtype=np.int64)
    if quick and ((M[:,None,:]+M[None,:,:]).max(axis=2)<=0).any():
        return None
    M=np.vstack((M,np.eye(k,dtype=np.int64)))
    sol=linprog(np.r_[np.zeros(k),1],A_ub=-np.column_stack((M,np.ones(len(M)))),
                b_ub=-np.ones(len(M)),bounds=[(None,None)]*k+[(0,None)])
    assert sol.success
    if sol.fun>.5:
        y,_=rat(-sol.ineqlin.marginals)
        assert y.min()>=0 and y.max()>0 and not (y@M).any()
        return None
    x,q=rat(sol.x[:k])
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
    h=np.zeros(len(sites),dtype=int)
    for k in range(8):
        h[ix[k,0]]=sum(a[:k])
        h[ix[0,k]]=sum(c[:k])
        h[ix[7-k,k]]=sum(a)+sum(b[:k])
    return (a,b,c),slack(h)
Bfull=np.stack([boundary(r)[1] for r in 7*np.eye(18,dtype=np.int64)],axis=1)
def hull(B0,x,d):
    B=B0@x
    m,p=A.shape
    sol=linprog(np.r_[np.zeros(p+1),-np.ones(m)],
                A_ub=np.column_stack((-A,-B,np.eye(m))),b_ub=np.zeros(m),
                bounds=[(None,None)]*p+[(1,None)]+[(0,1)]*m)
    assert sol.success
    v,q=rat(sol.x[:p+1])
    y,_=rat(-sol.ineqlin.marginals)
    s=A@v[:p]+B*v[p]
    assert v[p]>=q and s.min()>=0 and y.min()>=0
    assert not (y@A).any() and not (y@B0).any() and np.array_equal(y>0,s==0)
    T=np.flatnonzero(s==0)
    E=sp.Matrix(A[T].tolist()) if len(T) else sp.zeros(0,p)
    rows=T[list(E.T.rref()[1])]
    piv=list(E.rref()[1])
    free=[j for j in range(p) if j not in piv]
    assert len(free)==d
    P=np.zeros((p,d),dtype=np.int64)
    C=np.zeros((p,len(x)),dtype=np.int64)
    D=1
    if piv:
        K=sp.Matrix(A[np.ix_(rows,piv)].tolist()).inv()
        D=lcm(*(int(x.q) for x in K))
        K=np.array(K*D,dtype=np.int64)
        P[piv]=-K@A[np.ix_(rows,free)]
        C[piv]=-K@B0[rows]
    P[free]=D*np.eye(d,dtype=np.int64)
    R,b=A@P,A@C+D*B0
    assert not R[T].any() and not b[T].any()
    return D,P,C,R,b,free

def dets(B):
    # Fraction-free elimination with individual row pivoting. Singular
    # batches get a dummy pivot, and their returned determinant is zero.
    B=B.copy()
    m,d,_=B.shape
    assert d<=5 and abs(B).max()<=8
    a=np.arange(m)
    sign=np.ones(m,dtype=np.int64)
    prev=np.ones(m,dtype=np.int64)
    for i in range(d-1):
        col=B[:,i:,i]!=0
        j=i+col.argmax(axis=1)
        sign[j!=i]*=-1
        empty=~col.any(axis=1)
        sign[empty]=0
        tmp=B[:,i].copy()
        B[:,i]=B[a,j]
        B[a,j]=tmp
        B[empty,i,i]=1
        pivot=B[:,i,i].copy()
        U=(B[:,i+1:,i+1:]*pivot[:,None,None]-
           B[:,i+1:,i,None]*B[:,None,i,i+1:])
        valid=sign!=0
        assert not (U[valid]%prev[valid,None,None]).any()
        B[:,i+1:,i+1:]=U//prev[:,None,None]
        prev=pivot
    return sign*B[:,-1,-1]

def maps(D,P,C,R,b,L):
    d=P.shape[1]
    Q=uq(np.column_stack((R,b)))
    R0,b0=Q[:,:d],Q[:,d:]
    # A parallel inequality with componentwise larger ordinary-gap
    # intercept is strictly weaker throughout the positive gap orthant.
    keep=[]
    for i,v in enumerate(R0):
        group=np.flatnonzero((R0==v).all(axis=1))
        if v.any() and not ((b0[group]<=b0[i]).all(axis=1)&(group!=i)).any():
            keep.append(i)
    RN,bN=R0[keep],b0[keep]
    sg=np.sign(RN[np.arange(len(RN)),(RN!=0).argmax(axis=1)])
    N,idx=np.unique(RN*sg[:,None],axis=0,return_inverse=True)
    groups=[np.flatnonzero(idx.ravel()==i) for i in range(len(N))]
    J=np.array(list(combinations(range(len(N)),d)))
    dd=dets(N[J])
    ok=dd!=0
    if D==1 and not ((C@L)%7).any() and not ((bN@L)%7).any():
        ok &= abs(dd)>1
    J,dd=J[ok],dd[ok]
    if not len(J):
        return
    ad=np.rint(np.linalg.inv(N[J])*abs(dd)[:,None,None]).astype(np.int64)
    assert np.array_equal(N[J]@ad,abs(dd)[:,None,None]*np.eye(d,dtype=int))
    seen=set()
    # Expand signed parallel classes only for potentially nonintegral bases.
    for jj,det,inv in zip(J,abs(dd),ad):
        inds=np.array(list(product(*(groups[i] for i in jj))),dtype=np.int64)
        num=-(inv@(sg[inds,None]*bN[inds]))
        V=(det*C+P@num)@L
        den=7*D*int(det)
        bad=(V%den).any(axis=(1,2))
        if not bad.any():
            continue
        V,num=V[bad],num[bad]
        W=R0@num+det*b0
        ok=~((W.max(axis=2)<=0)&W.any(axis=2)).any(axis=1)
        for i in np.flatnonzero(ok):
            g=int(np.gcd.reduce(np.r_[den,V[i].ravel()]))
            t,V0=den//g,V[i]//g
            key=t,V0.tobytes()
            if key in seen:
                continue
            seen.add(key)
            U=W[i]
            if interior(U[U.any(axis=1)],True) is not None:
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

def cover(V,t,r,H,Bz,P,D,free,offsets,stats):
    W=A@V+t*Bz
    lo0=(A@r)%t
    dx=(offsets*t-r[free])@P.T
    dx=dx[((dx%D)==0).all(axis=1)]//D
    dx=dx[((dx+r)%t==0).all(axis=1)]
    req=np.maximum(-dx@A.T,0)
    stack=[(lo0,np.full(len(W),-1,dtype=np.int64))]
    nodes=0
    while stack:
        nodes+=1
        if nodes>80:
            return False
        lo,hi=stack.pop()
        if ((req<=lo).all(axis=1)).sum()>=4:
            stats['immediate_four']+=1
            continue
        j=np.flatnonzero(hi>=0)
        E=np.vstack((H,W,-W[j]))
        f=np.r_[np.ones(len(H),dtype=np.int64),lo,-hi[j]]
        nz=E.any(axis=1)
        if (f[~nz]>0).any():
            stats['empty_leaf']+=1
            continue
        E,f=E[nz],f[nz]
        div=np.gcd.reduce(abs(E),axis=1)
        E,f=E//div[:,None],-((-f)//div)
        p=E.shape[1]
        sol=linprog(np.r_[np.zeros(p),1],A_ub=-np.column_stack((E,np.ones(len(E)))),
                    b_ub=-f,bounds=[(None,None)]*p+[(0,None)])
        assert sol.success
        if sol.fun>1e-8:
            y,_=rat(-sol.ineqlin.marginals)
            assert y.min()>=0 and not (y@E).any() and y@f>0
            stats['empty_leaf']+=1
            continue
        avail=((hi<0)|(req<=hi)).all(axis=1)
        lo=lo.copy()
        # Ask first for minima needed by the nearest currently missing
        # witnesses; never re-solve an already certified slack minimum.
        queried=np.zeros(len(W),dtype=bool)
        while True:
            missing=req[avail]>lo
            if (~missing.any(axis=1)).sum()>=4:
                break
            poss=missing.any(axis=1)&~missing[:,queried].any(axis=1)
            if not poss.any():
                break
            rows=missing[poss]
            target=rows[rows.sum(axis=1).argmin()]
            j=int(np.flatnonzero(target)[0])
            sol=linprog(W[j],A_ub=-E,b_ub=-f,bounds=(None,None))
            assert sol.success
            y,q=rat(-sol.ineqlin.marginals)
            assert y.min()>=0 and np.array_equal(y@E,q*W[j])
            v=int(y@f)-q*int(lo0[j])
            lo[j]=max(lo[j],int(lo0[j])+t*(-((-v)//(q*t))))
            queried[j]=True
        if ((req<=lo).all(axis=1)).sum()>=4:
            stats['four_after_dual']+=1
            continue
        if ((hi>=0)&(lo>hi)).any():
            stats['empty_leaf']+=1
            continue
        if avail.sum()<4:
            return False
        miss=np.maximum(req[avail]-lo,0)
        miss=miss[miss.any(axis=1)]
        best=miss[np.argmin((miss>0).sum(axis=1)*1000+miss.sum(axis=1))]
        i=int(np.flatnonzero(best)[0])
        u=int(lo[i])+t*((int(best[i])+t-1)//t)
        assert hi[i]<0 or u<=hi[i]
        h1=hi.copy()
        h1[i]=u-t
        l1=lo.copy()
        l1[i]=u
        stack.extend([(l1,hi),(lo,h1)])
    return True

for d,skip in [(4,1367),(5,0)]:
    pats=patterns(d)
    if d==4:
        assert pats[skip]==(17,57,59)
    stats,denoms=Counter(),Counter()
    opened=[]
    done=0
    offs=np.array(list(product(range(-1,3),repeat=d)),dtype=np.int64)
    more=np.array(list(product(range(-2,4),repeat=d)),dtype=np.int64)
    for pat in pats[skip:]:
        if time.monotonic()-start>273:
            break
        pos=[6*i+j for i,m in enumerate(pat) for j in range(6) if m>>j&1]
        k=len(pos)
        G=F[:,pos]
        x=interior(G,False)
        if x is None:
            stats['strict_impossible']+=1
        else:
            size=np.array([i%6+1 for i in pos])
            L=np.eye(k,dtype=np.int64)
            L[0,0]=7
            L[0,1:]=(-size[1:]*pow(int(size[0]),-1,7))%7
            B0=Bfull[:,pos]
            assert not ((B0@L)%7).any()
            Bz=(B0@L)//7
            D,P,C,R,b,free=hull(B0,x,d)
            H=None
            bad=False
            for V,t in maps(D,P,C,R,b,L):
                if H is None:
                    small=[]
                    G0=primitive(G)
                    for v in G0[G0.sum(axis=1).argsort()]:
                        if v.min()>=0 or any((u<=v).all() for u in small):
                            continue
                        small.append(v)
                    H=primitive(np.vstack([np.eye(k,dtype=np.int64)]+small)@L)
                denoms[t]+=1
                for r in residues(V,t):
                    if cover(V,t,r,H,Bz,P,D,free,offs,stats) or cover(V,t,r,H,Bz,P,D,free,more,stats):
                        stats['covered_residues']+=1
                    else:
                        bad=True
                        stats['open_residues']+=1
                        if len(opened)<4:
                            opened.append((pat,t,tuple(r.tolist())))
            stats['integral_faces' if H is None else 'open_faces' if bad else 'fractional_faces_covered']+=1
        done+=1
        if done%200==0:
            print('dimension',d,'through index',skip+done,'stats',dict(stats),
                  'seconds',round(time.monotonic()-start,1),flush=True)
    print('dimension',d,'index range [start,stop)',(skip,skip+done),'of',len(pats),
          'next',pats[skip+done:skip+done+1],'stats',dict(stats),
          'fractional map denominators',dict(denoms),'unresolved examples',opened,
          'seconds',round(time.monotonic()-start,1),flush=True)
    if skip+done<len(pats):
        break
```

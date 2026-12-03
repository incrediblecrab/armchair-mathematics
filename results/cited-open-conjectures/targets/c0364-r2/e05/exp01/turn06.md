```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from fractions import Fraction
from math import lcm
import time
import numpy as np
import sympy as sp
from scipy.optimize import linprog

start=time.monotonic()
def lr(a,b,c,cap=2):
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
patterns=[p for p in combinations_with_replacement(range(1,64),3)
          if sum(map(cost,p))==12 and p<=tuple(sorted(map(dual,p)))]
def uq(X):
    X=np.ascontiguousarray(X)
    return X[np.unique(X.view(np.dtype((np.void,X.dtype.itemsize*X.shape[1]))),
                       return_index=True)[1]]
def rat(x):
    v=[Fraction(float(t)).limit_denominator(100000) for t in x]
    q=lcm(*(t.denominator for t in v))
    assert q<10**8
    return np.array([int(t*q) for t in v],dtype=np.int64),q
def strict(G):
    # Return an integral strictly feasible gap vector, or certify emptiness.
    G=G[G.any(axis=1)]
    if not len(G):
        raise ValueError("empty inequality system")
    if (G.max(axis=1)<=0).any():
        return None
    G=uq(G//np.gcd.reduce(abs(G),axis=1)[:,None])
    if G.sum(axis=1).min()>0:
        return np.ones(G.shape[1],dtype=np.int64)
    k=G.shape[1]
    sol=linprog(np.ones(k),A_ub=-G,b_ub=-np.ones(len(G)),method='highs')
    if sol.success:
        z,q=rat(sol.x)
        assert (G@z>=q).all()
        return z
    assert sol.status==2
    alt=linprog(np.ones(len(G)),A_eq=np.vstack((G.T,np.ones(len(G)))),
                b_eq=np.r_[np.zeros(k),1],method='highs')
    assert alt.success
    y,_=rat(alt.x)
    assert y.min()>=0 and y.max()>0 and not (y@G).any()
    return None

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
    assert not (R[T]).any() and not (b[T]).any()
    return D,P,C,R,b

def classify(pat,stats):
    pos=[6*i+j for i,m in enumerate(pat) for j in range(6) if m>>j&1]
    k=len(pos)
    eye=np.eye(k,dtype=np.int64)
    G=F[:,pos]
    if (~G.any(axis=1)).any():
        return 'no_strict',None
    x=strict(np.vstack((G,eye)))
    if x is None:
        return 'no_strict',None
    size=np.array([i%6+1 for i in pos])
    L=eye.copy()
    L[0,0]=7
    L[0,1:]=(-size[1:]*pow(int(size[0]),-1,7))%7
    assert not (size@L%7).any()
    B0=Bfull[:,pos]
    D,P,C,R,b=atlas(B0,x)
    constraints=uq(np.column_stack((R,b)))
    R,b=constraints[:,:3],constraints[:,3:]
    I=np.array(list(combinations(np.flatnonzero(R.any(axis=1)),3)))
    x,y,z=R[I].transpose(1,0,2)
    adj=np.stack((np.cross(y,z),np.cross(z,x),np.cross(x,y)),axis=2)
    det=(x*adj[:,:,0]).sum(axis=1)
    ok=det!=0
    den=abs(det[ok])
    num=-(adj[ok]@b[I[ok]])*np.sign(det[ok])[:,None,None]
    stats['independent_bases']+=len(num)
    # h(x)=(den*C+P*num)*x/(7*D*den) for actual unscaled gaps x.
    V=den[:,None,None]*C+P@num
    denom=7*D*den
    suspect=((V@L)%denom[:,None,None]).any(axis=(1,2))
    stats['integral_vertex_maps']+=int((~suspect).sum())
    if not suspect.any():
        return 'universally_integral',None
    den,num,V,denom=den[suspect],num[suspect],V[suspect],denom[suspect]
    S=R@num+den[:,None,None]*b
    bad=((S.max(axis=2)<=0)&S.any(axis=2)).any(axis=1)
    stats['no_generic_vertex_by_sign']+=int(bad.sum())
    # Any vertex over a nongeneric strict boundary is a limit of vertices
    # over generic boundaries: choose a linear functional uniquely exposing
    # it, and perturb the boundary within its face. There are finitely many
    # basis maps. Thus integral-affine maps on the full-dimensional chambers
    # suffice, even when the particular boundary is on a chamber wall.
    seen=set()
    for i in np.flatnonzero(~bad):
        g=np.gcd.reduce(np.r_[denom[i],V[i].ravel()])
        key=(int(denom[i]//g),(V[i]//g).tobytes())
        if key in seen:
            continue
        seen.add(key)
        u=strict(np.vstack((S[i],eye)))
        if u is None:
            stats['no_generic_vertex_by_exact_LP']+=1
            continue
        # Construct an actual integral boundary with a fractional vertex.
        # u lies in the open vertex chamber; add a trace-lattice basis
        # vector witnessing nonintegrality to a sufficiently large multiple.
        G0=F[:,pos]
        assert (G0@u>=0).all()
        if (G0@u==0).any():
            u=strict(np.vstack((S[i],eye,G0)))
            if u is None:
                continue
        j=int(np.flatnonzero(((V[i]@L)%denom[i]).any(axis=0))[0])
        shift=L[:,j]
        W=np.vstack((S[i],eye,G0))
        W=W[W.any(axis=1)]
        assert (W@u>0).all()
        m=max(1,int(np.max((-W@shift)//(denom[i]*(W@u))))+1)
        gaps=int(denom[i])*m*u+shift
        full=np.zeros(18,dtype=np.int64)
        full[pos]=gaps
        w,B=boundary(full)
        t=int(denom[i])
        h=V[i]@gaps
        assert (h%t).any() and (A@h+t*B>=0).all() and (F@full>0).all()
        gcd=int(np.gcd.reduce(np.r_[t,h]))
        return 'fractional_vertex_possible',(pat,w,t//gcd,tuple((h//gcd).tolist()))
    return 'universally_integral',None

stats,counts=Counter(),Counter()
frac=[]
stable=[]
for idx,p in enumerate(patterns):
    if time.monotonic()-start>277:
        break
    outcome,witness=classify(p,stats)
    counts[outcome]+=1
    if witness:
        frac.append(witness)
    elif outcome=='universally_integral':
        stable.append(p)
    if (idx+1)%400==0:
        print('processed',idx+1,dict(counts),'elapsed',round(time.monotonic()-start,1),flush=True)
print('Dimension-three strict-face vertex filter for the boundary sieve:',
      dict(counts),'total patterns',len(patterns),'basis statistics',dict(stats),
      'first universally covered',stable[:5],
      'first fractional-vertex patterns (not coefficient-three certificates)',
      [w[0] for w in frac[:20]],'smallest constructed benchmark',
      min(frac,key=lambda w:sum(w[1][2])) if frac else None,
      'elapsed',round(time.monotonic()-start,1),flush=True)
```

```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import lru_cache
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
    c=[0]+[k for k in range(1,7) if m>>(k-1)&1]+[7]
    return sum((b-a)*(b-a-1)//2 for a,b in zip(c,c[1:]))
def dual(m):
    return int(f'{m:06b}'[::-1],2)
patterns=[p for p in combinations_with_replacement(range(1,64),3)
          if sum(map(cost,p))==12 and p<=tuple(sorted(map(dual,p)))]
def rat(x):
    v=[Fraction(float(t)).limit_denominator(100000) for t in x]
    q=lcm(*(t.denominator for t in v))
    return np.array([int(t*q) for t in v],dtype=np.int64),q

sites=[(i,j) for i in range(8) for j in range(8-i)]
ix={p:i for i,p in enumerate(sites)}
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
Af=slack(np.eye(len(sites),dtype=np.int64))
A=Af[:,inside]
edges=[[ix[k,0] for k in range(8)],[ix[7-k,k] for k in range(8)],
       [ix[0,k] for k in range(8)]]
pairs={}
for i,j in combinations(range(len(rh)),2):
    pairs[tuple(Af[i]+Af[j])]=(i,j)
gaprh=[]
for E in edges:
    for k in range(1,7):
        v=np.zeros(len(sites),dtype=int)
        v[E[k-1]],v[E[k]],v[E[k+1]]=-1,2,-1
        gaprh.append(pairs[tuple(v)])
gaprh=np.array(gaprh)
balance=[]
for p in inside:
    incident=np.flatnonzero((rh[:,:2]==p).any(axis=1))
    other=np.where(rh[incident,0]==p,rh[incident,1],rh[incident,0])
    dx=np.array([sites[j] for j in other])-sites[p]
    for v in (dx[:,0],dx[:,1],dx.sum(axis=1)):
        a,b=incident[v>0],incident[v<0]
        assert len(a)==len(b)==2 and np.array_equal(Af[a].sum(axis=0),Af[b].sum(axis=0))
        balance.extend([tuple(a)+tuple(b),tuple(b)+tuple(a)])
bal=np.array(balance)

def sample(pat):
    pos=[6*i+j for i,m in enumerate(pat) for j in range(6) if m>>j&1]
    G=np.vstack((F[:,pos],np.eye(len(pos),dtype=int)))
    if (G.max(axis=1)<=0).any():
        return None
    G=G//np.gcd.reduce(abs(G),axis=1)[:,None]
    G=np.ascontiguousarray(G)
    G=G[np.unique(G.view(np.dtype((np.void,G.itemsize*G.shape[1]))),return_index=True)[1]]
    res=linprog(np.ones(len(pos)),A_ub=-G,b_ub=-np.ones(len(G)),method='highs')
    if not res.success:
        assert res.status==2
        eq=np.vstack((G.T,np.ones(len(G))))
        y=linprog(np.zeros(len(G)),A_eq=eq,b_eq=np.r_[np.zeros(len(pos)),1],method='highs')
        assert y.success
        v,_=rat(y.x)
        assert v.min()>=0 and v.max()>0 and not (v@G).any()
        return None
    x,q=rat(res.x)
    assert (G@x>=q).all()
    g=np.zeros(18,dtype=int)
    g[pos]=x
    if np.tile(np.arange(1,7),3)@g%7:
        g*=7
    a,b,h=[tuple(np.cumsum(np.r_[r,0][::-1])[::-1].tolist()) for r in g.reshape(3,6)]
    t=(sum(a)+sum(b)+sum(h))//7
    c=tuple(t-i for i in reversed(h))
    h=np.zeros(len(sites),dtype=np.int64)
    for k in range(8):
        h[edges[0][k]]=sum(a[:k])
        h[edges[1][k]]=sum(a)+sum(b[:k])
        h[edges[2][k]]=sum(c[:k])
    return (a,b,c),slack(h)

def hull(B):
    m,p=A.shape
    res=linprog(np.r_[np.zeros(p+1),-np.ones(m)],
                A_ub=np.column_stack((-A,-B,np.eye(m))),b_ub=np.zeros(m),
                bounds=[(None,None)]*p+[(1,None)]+[(0,1)]*m,method='highs')
    assert res.success
    v,q=rat(res.x[:p+1])
    y,_=rat(-res.ineqlin.marginals)
    s=A@v[:p]+B*v[p]
    assert v[p]>=q and s.min()>=0 and y.min()>=0
    assert not (y@A).any() and y@B==0 and np.array_equal(y>0,s==0)
    T=s==0
    N=sp.Matrix.hstack(*sp.Matrix(A[T].tolist()).nullspace())
    assert N.shape==(15,3)
    D=lcm(*(int(x.q) for x in N))
    P=np.array(N*D,dtype=np.int64)
    assert not (A[T]@P).any()
    return T,P,D

def cross(x,y):
    a,b,c=x
    d,e,f=y
    return (b*f-c*e,c*d-a*f,a*e-b*d)
def spans(mv,r):
    if len(mv)>=3:
        return True
    if not mv:
        return False
    if cross(mv[0],r)==(0,0,0):
        return True
    if len(mv)==1:
        return False
    z=cross(mv[0],mv[1])
    return z!=(0,0,0) and sum(x*y for x,y in zip(z,r))==0
def bits(b):
    return int.from_bytes(np.packbits(b,bitorder='little').tobytes(),'little')

def geometry(P,D):
    R=A@P
    N=np.unique(R[R.any(axis=1)],axis=0)
    i,j=np.triu_indices(len(N),1)
    rays=np.cross(N[i],N[j])
    rays=rays[rays.any(axis=1)]
    rays//=np.gcd.reduce(abs(rays),axis=1)[:,None]
    rays=np.unique(np.vstack((rays,-rays)),axis=0)
    Z=np.array(list(product(range(-3,4),repeat=3)))
    Z=np.unique(np.vstack((Z,rays,D*rays)),axis=0)
    Z=Z[Z.any(axis=1)&((Z@P.T)%D==0).all(axis=1)]
    defic=np.maximum(-(Z@R.T//D),0)
    assert defic.max()<32000
    Z=[tuple(map(int,z)) for z in Z]
    easy=[(bits(v>0),z) for v,z in zip(defic,Z) if v.max()<=1]
    hard=[]
    for r in rays:
        L=R@r<0
        mask=bits(L)
        rt=tuple(map(int,r))
        if not spans([z for m,z in easy if not (m&~mask)],rt):
            hard.append((rt,L.astype(np.int16)))
    return R,Z,defic.astype(np.int16),len(rays),hard

# A failure of the four-hive sieve in dimension three would leave an
# integer anchor and a tangent arrangement ray outside its integer-move span.
# A ray imposes the lower slack vector L=1_{Ar<0}. Boosting an actual
# slack vector can only preserve the certified moves, just as adding a hive
# preserves a boundary's four witnesses.
stats=Counter()
remaining=[]
examples={}
for pat in patterns:
    sm=sample(pat)
    if sm is None:
        stats['strict_impossible']+=1
        continue
    w,B=sm
    T,P,D=hull(B)
    R,Z,defic,nr,hard=geometry(P,D)
    stats['strict_faces']+=1
    stats['oriented_rays']+=nr
    stats['root_ray_certificates']+=nr-len(hard)
    if hard:
        remaining.append((pat,w,T,P,D,R,Z,defic,hard))
    else:
        stats['whole_faces_at_root']+=1
print('dimension 3 root sieve:',dict(stats),'faces still open',len(remaining),
      'elapsed',round(time.monotonic()-start,1),flush=True)

leaves=Counter()
open_cases=[]
completed=0
for pat,w,T,P,D,R,Z,defic,hard in remaining:
    if time.monotonic()-start>273:
        break
    pos=[6*i+j for i,m in enumerate((pat[0],pat[1],dual(pat[2]))) for j in range(6) if m>>j&1]
    gaps=gaprh[pos]
    # If reduced normals have a positive circuit, not every member can
    # occur tight at an anchor of a full-dimensional fiber. Otherwise their
    # nonnegative dependence would force all its members tight everywhere.
    unit=R.copy()
    nz=unit.any(axis=1)
    unit[nz]//=np.gcd.reduce(abs(unit[nz]),axis=1)[:,None]
    classes,index=np.unique(unit,axis=0,return_inverse=True)
    index=index.ravel()
    @lru_cache(maxsize=2048)
    def circuit(cids):
        S=classes[list(cids)]
        table={tuple(v):i for i,v in enumerate(S)}
        for i,v in enumerate(S):
            j=table.get(tuple(-v))
            if j is not None:
                return (cids[i],cids[j])
        if len(S)<3:
            return ()
        eq=np.vstack((S.T,np.ones(len(S))))
        res=linprog(np.zeros(len(S)),A_eq=eq,b_eq=[0,0,0,1],method='highs')
        if not res.success:
            return ()
        y,_=rat(res.x)
        assert y.min()>=0 and y.max()>0 and not (y@S).any()
        return tuple(cids[i] for i in np.flatnonzero(y))
    face_ok=True
    for r,L0 in hard:
        if time.monotonic()-start>273:
            face_ok=False
            break
        todo=[L0]
        seen=set()
        unresolved=None
        while todo:
            L=todo.pop()
            key=L.tobytes()
            if key in seen:
                continue
            seen.add(key)
            if len(seen)>450:
                unresolved=('node_budget',L.tolist())
                break
            ii=np.flatnonzero((defic<=L).all(axis=1))
            if len(ii)>=3 or spans([Z[i] for i in ii],r):
                leaves['four' if len(ii)>=3 else 'span']+=1
                continue
            vals=L[bal[:,0]]+L[bal[:,1]]-L[bal[:,2]]-L[bal[:,3]]
            gv=1-L[gaps].sum(axis=1)
            candidates=[(tuple(j for j in bal[i,2:] if not T[j]),int(vals[i]))
                        for i in np.flatnonzero(vals>0)]
            candidates.extend((tuple(j for j in gaps[i] if not T[j]),int(gv[i]))
                              for i in np.flatnonzero(gv>0))
            if candidates:
                Q,k=min(candidates,key=lambda v:(len(v[0]),-v[1]))
                if not Q:
                    leaves['impossible']+=1
                    continue
                if len(Q)==1:
                    L=L.copy()
                    L[Q[0]]+=k
                    todo.append(L)
                else:
                    for a in range(k+1):
                        V=L.copy()
                        V[Q[0]]+=a
                        V[Q[1]]+=k-a
                        todo.append(V)
                continue
            zero=(L==0)&nz
            ids=tuple(map(int,np.unique(index[zero])))
            circ=circuit(ids) if ids else ()
            if circ:
                for i in circ:
                    V=L.copy()
                    V[(index==i)&zero]=1
                    todo.append(V)
                continue
            unresolved=('balanced_lower_slacks',L.tolist())
            break
        if unresolved is None:
            stats['branch_ray_certificates']+=1
        else:
            face_ok=False
            stats['unresolved_rays']+=1
            if len(open_cases)<3:
                open_cases.append((pat,w,r,unresolved))
    completed+=1
    if face_ok:
        stats['whole_faces_by_branching']+=1
    if completed%200==0:
        print('branch faces visited',completed,'certificates',stats['branch_ray_certificates'],
              'unresolved rays',stats['unresolved_rays'],'elapsed',round(time.monotonic()-start,1),flush=True)
print('final',dict(stats),'branch faces visited',completed,'of',len(remaining),
      'leaves',dict(leaves),'first open ray cases (not counterexamples)',open_cases,
      'elapsed',round(time.monotonic()-start,1),flush=True)
```

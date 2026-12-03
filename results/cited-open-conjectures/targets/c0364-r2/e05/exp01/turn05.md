```python
from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction
from math import lcm
from collections import Counter
import time
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from pysat.solvers import Solver

start = time.monotonic()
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

def rat(x):
    v=[Fraction(float(t)).limit_denominator(100000) for t in x]
    q=lcm(*(t.denominator for t in v))
    assert q<10**8
    return np.array([int(t*q) for t in v],dtype=np.int64),q
def uq(X):
    X=np.ascontiguousarray(X)
    return X[np.unique(X.view(np.dtype((np.void,X.dtype.itemsize*X.shape[1]))),
                       return_index=True)[1]]

def cone(pat):
    pos=[6*i+j for i,m in enumerate(pat) for j in range(6) if m>>j&1]
    k=len(pos)
    G=F[:,pos]
    if (G.max(axis=1)<=0).any():
        return None
    G=uq(G//np.gcd.reduce(abs(G),axis=1)[:,None])
    small=np.zeros((len(G),k),dtype=np.int64)
    m=0
    for v in G[G.sum(axis=1).argsort()]:
        if v.min()>=0 or (small[:m]<=v).all(axis=1).any():
            continue
        small[m]=v
        m+=1
    G=np.vstack((np.eye(k,dtype=np.int64),small[:m]))
    size=np.array([i%6+1 for i in pos])
    L=np.eye(k,dtype=np.int64)
    L[0,0]=7
    L[0,1:]=(-size[1:]*pow(int(size[0]),-1,7))%7
    H=G@L
    H=uq(H//np.gcd.reduce(abs(H),axis=1)[:,None])
    e=np.ones(len(H),dtype=int)
    test=linprog(L.sum(axis=0),A_ub=-H,b_ub=-e,bounds=(None,None),method='highs')
    if not test.success:
        assert test.status==2
        alt=linprog(e,A_eq=np.vstack((H.T,e)),b_eq=np.r_[np.zeros(k),1],method='highs')
        assert alt.success
        y,_=rat(alt.x)
        assert y.min()>=0 and y.max()>0 and not (y@H).any()
        return None
    z,q=rat(test.x)
    assert (H@z>=q).all()
    # Discard inequalities only on an exact conic-combination certificate.
    keep=list(range(len(H)))
    for i in keep.copy():
        other=[j for j in keep if j!=i]
        R=H[other]
        sol=linprog(np.ones(len(R)),A_eq=R.T,b_eq=H[i],method='highs')
        if sol.success:
            y,q=rat(sol.x)
            assert y.min()>=0 and np.array_equal(y@R,q*H[i])
            keep.remove(i)
    return pos,L,H[keep]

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
def atlas(B):
    m,p=A.shape
    sol=linprog(np.r_[np.zeros(p+1),-np.ones(m)],
                A_ub=np.column_stack((-A,-B,np.eye(m))),b_ub=np.zeros(m),
                bounds=[(None,None)]*p+[(1,None)]+[(0,1)]*m,method='highs')
    assert sol.success
    v,q=rat(sol.x[:p+1])
    y,_=rat(-sol.ineqlin.marginals)
    s=A@v[:p]+B*v[p]
    assert v[p]>=q and s.min()>=0 and y.min()>=0
    assert not (y@A).any() and y@B==0 and np.array_equal(y>0,s==0)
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
    P[piv]=-K@A[np.ix_(rows,free)]
    P[free]=D*np.eye(3,dtype=np.int64)
    R=A@P
    M,idx=np.unique(R,axis=0,return_inverse=True)
    I=np.array(list(combinations(range(len(M)),3)))
    x,y,z=M[I].transpose(1,0,2)
    adj=np.stack((np.cross(y,z),np.cross(z,x),np.cross(x,y)),axis=1)
    det=(x*adj[:,0]).sum(axis=1)
    ok=det!=0
    return T,rows,piv,K,D,P,M,idx.ravel(),I[ok],adj[ok]*np.sign(det[ok])[:,None,None],abs(det[ok])
def witnesses(B,data):
    T,rows,piv,K,D,P,M,idx,I,adj,den=data
    C=np.zeros(15,dtype=np.int64)
    C[piv]=-K@B[rows]
    b=A@C+D*B
    assert not b[T].any()
    rhs=np.full(len(M),2**50,dtype=np.int64)
    np.minimum.at(rhs,idx,b)
    num=(-rhs[I,None]*adj).sum(axis=1)
    ok=(num@M.T+den[:,None]*rhs>=0).all(axis=1)
    num,den=num[ok],den[ok]
    assert len(den)
    lo=(-((-num)//den[:,None])).min(axis=0)
    hi=(num//den[:,None]).max(axis=0)
    pts=[]
    for z in product(*(range(i,j+1) for i,j in zip(lo,hi))):
        h=C+P@z
        if (h%D).any():
            continue
        h//=D
        if (A@h+B>=0).all():
            pts.append(tuple(h.tolist()))
            if len(pts)==4:
                break
    verts=[]
    if len(pts)<4:
        dif=[]
        for u,t in zip(num,den):
            if verts:
                delta=(u*den[0]-num[0]*t).tolist()
                if sp.Matrix(dif+[delta]).rank()==len(dif):
                    continue
                dif.append(delta)
            verts.append((int(t*D),tuple((t*C+P@u).tolist())))
            if len(verts)==4:
                break
        assert len(verts)==4
    return pts,verts

class Budget(Exception):
    pass

def minimum(H,L,upper,deadline,stats):
    # Certified integer branch-and-bound on trace-lattice coordinates.
    # An empty region returns the subset of upper bounds used by its proof.
    m,k=H.shape
    c=L.sum(axis=0)
    U=list(upper)
    J=[i for i,t in U]
    V=np.vstack((H,-H[J]))
    b=np.r_[np.ones(m,dtype=np.int64),[-t for i,t in U]].astype(np.int64)
    best=None
    obj=None
    calls=0
    def search(V,b):
        nonlocal best,obj,calls
        calls+=1
        if calls>240 or time.monotonic()>deadline:
            raise Budget
        stats['LP_nodes']+=1
        sol=linprog(c,A_ub=-V,b_ub=-b,bounds=(None,None),method='highs')
        if not sol.success:
            assert sol.status==2
            alt=linprog(np.ones(len(b)),A_eq=np.vstack((V.T,b)),
                        b_eq=np.r_[np.zeros(k),1],method='highs')
            assert alt.success
            y,_=rat(alt.x)
            assert y.min()>=0 and not (y@V).any() and y@b>0
            return {U[j] for j in range(len(U)) if y[m+j]}
        z,q=rat(sol.x)
        y,t=rat(-sol.ineqlin.marginals)
        assert (V@z>=b*q).all() and y.min()>=0 and np.array_equal(y@V,t*c)
        assert int(y@b)*q==int(c@z)*t
        if obj is not None and int(c@z)>(obj-1)*q:
            return set()
        if q==1:
            obj=int(c@z)
            best=z
            return set()
        j=int(np.flatnonzero(z%q)[0])
        v=np.eye(k,dtype=np.int64)[j]
        a=int(z[j])//q
        return search(np.vstack((V,-v)),np.r_[b,-a]) | search(np.vstack((V,v)),np.r_[b,a+1])
    core=search(V,b)
    return best,core

def sieve(pat,desc,deadline):
    pos,L,H=desc
    stats=Counter()
    seeds=[]
    exceptions=[]
    data=None
    first=None
    ids={}
    values=[]
    def var(i,t):
        key=(int(i),int(t))
        if key not in ids:
            ids[key]=len(values)+1
            values.append(key)
            for (j,u),w in list(ids.items()):
                if j==i and u!=t:
                    hi,lo=(ids[key],w) if t>u else (w,ids[key])
                    sat.add_clause([-hi,lo])
        return ids[key]

    with Solver(name='g3') as sat:
        while time.monotonic()<deadline and len(seeds)<180:
            sat.set_phases(list(range(1,len(values)+1)))
            if not sat.solve():
                return 'covered',stats,first,exceptions
            model=sat.get_model() or []
            U={}
            for v in model:
                if v<0:
                    i,t=values[-v-1]
                    U[i]=min(U.get(i,t-1),t-1)
            # Drop upper bounds if the remaining ones still exclude every seed.
            for i in list(U):
                if all(any(j!=i and u<h[j] for j,u in U.items()) for h in seeds):
                    del U[i]
            try:
                z,core=minimum(H,L,list(U.items()),deadline,stats)
            except Budget:
                return 'budget',stats,first,exceptions
            if z is None:
                assert core
                sat.add_clause([var(i,t+1) for i,t in core])
                stats['infeasible_cores']+=1
                continue
            heights=H@z
            assert heights.min()>=1 and not any((heights>=v).all() for v in seeds)
            g=np.zeros(18,dtype=np.int64)
            g[pos]=L@z
            assert g.min()>=0 and (F@g>0).all()
            w,B=boundary(g)
            if data is None:
                data=atlas(B)
            pts,vs=witnesses(B,data)
            if len(pts)<4:
                assert lr(*w,4)==len(pts)
                exceptions.append((pat,w,pts,vs))
                return 'small_fiber',stats,first,exceptions
            if first is None:
                first=(w,pts)
            seeds.append(heights)
            stats['four_hive_seeds']+=1
            sat.add_clause([-var(i,t) for i,t in enumerate(heights) if t>1])
        return 'budget',stats,first,exceptions

tot=Counter()
distribution=Counter()
details=[]
opened=[]
for pat in patterns:
    if time.monotonic()-start>267:
        break
    desc=cone(pat)
    if desc is None:
        tot['impossible']+=1
        continue
    status,stats,first,ex=sieve(pat,desc,min(start+279,time.monotonic()+3.5))
    tot[status]+=1
    tot.update(stats)
    if status=='covered':
        distribution[stats['four_hive_seeds']]+=1
        if len(details)<3:
            details.append((pat,len(desc[2]),dict(stats),first))
    elif len(opened)<5:
        opened.append((pat,len(desc[2]),dict(stats)))
    if ex:
        print('EXHAUSTIVE SMALL FIBER',ex,flush=True)
        break
    if (tot['covered']+tot['budget'])%80==0:
        print('progress',pat,dict(tot),'seconds',round(time.monotonic()-start,1),flush=True)
print('Dimension-three strict boundary-semigroup sieve, unbounded partition size:',
      dict(tot),'distribution of seed counts for completely covered faces',dict(distribution),
      'first complete certificates (pattern, facet count, statistics, first seed and its four hives)',
      details,'first unfinished',opened,'last visited',pat,'elapsed',round(time.monotonic()-start,1),
      flush=True)
```

```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from fractions import Fraction
from math import lcm
import time
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.spatial import Delaunay, QhullError

start = time.monotonic()
n = 7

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
def faces(d):
    return [p for p in combinations_with_replacement(range(1,64),3)
            if sum(map(cost,p))==15-d and p<=tuple(sorted(map(dual,p)))]
def uq(X):
    X=np.ascontiguousarray(X)
    return X[np.unique(X.view(np.dtype((np.void,X.dtype.itemsize*X.shape[1]))),
                       return_index=True)[1]]

def rat(x):
    v=[Fraction(float(t)).limit_denominator(100000) for t in x]
    q=lcm(*(t.denominator for t in v))
    return np.array([int(t*q) for t in v],dtype=np.int64),q

def cone(pat):
    pos=[6*i+j for i,m in enumerate(pat) for j in range(6) if m>>j&1]
    k=len(pos)
    G=np.vstack((F[:,pos],np.eye(k,dtype=np.int64)))
    if (G.max(axis=1)<=0).any():
        return None
    size=np.array([i%6+1 for i in pos])
    L=np.eye(k,dtype=np.int64)
    L[0,0]=7
    L[0,1:]=(-size[1:]*pow(int(size[0]),-1,7))%7
    assert (size@L%7==0).all()
    # L maps Z^k bijectively to the trace-congruence lattice of gaps.
    H=G@L
    H=uq(H//np.gcd.reduce(abs(H),axis=1)[:,None])
    c=L.sum(axis=0)
    res=linprog(c,A_ub=-H,b_ub=-np.ones(len(H)),bounds=(None,None),method='highs')
    if not res.success:
        assert res.status==2
        eq=np.vstack((H.T,np.ones(len(H),dtype=np.int64)))
        rhs=np.r_[np.zeros(k),1]
        alt=linprog(np.zeros(len(H)),A_eq=eq,b_eq=rhs,method='highs')
        assert alt.success
        y,_=rat(alt.x)
        assert y.min()>=0 and y.max()>0 and not (y@H).any()
        return None
    z,q=rat(res.x)
    y,t=rat(-res.ineqlin.marginals)
    assert (H@z>=q).all() and (y>=0).all() and (y@H==t*c).all()
    assert int(y.sum())*q==int(c@z)*t
    g=np.zeros(18,dtype=np.int64)
    g[pos]=L@z
    return H,z,q,g

def universal_seed(H,z):
    # Every integral strict boundary has primitive facet heights >=1.
    # If tight-at-z normals generate every H row conically, every such
    # boundary is in z+S. Certify containment by exact barycentric signs.
    T=H[H@z==1]
    k=len(z)
    if len(T)<k or len(T)>k+12:
        return False
    if len(T)==k:
        sim=np.zeros(len(H),dtype=int)
        simplices=np.arange(k)[None,:]
    else:
        j=int(np.flatnonzero(z)[0])
        U=np.delete(T,j,axis=1)
        V=np.delete(H,j,axis=1)/(H@z)[:,None]
        try:
            tri=Delaunay(U)
            sim=tri.find_simplex(V,tol=1e-8)
            simplices=tri.simplices
        except QhullError:
            return False
        if sim.min()<0:
            return False
    for i in np.unique(sim):
        R=T[simplices[i]]
        det=round(np.linalg.det(R))
        if not det:
            return False
        adj=np.rint(np.linalg.inv(R)*abs(det)).astype(np.int64).astype(object)
        if not np.array_equal(adj@R,abs(det)*np.eye(k,dtype=int)):
            return False
        if (H[sim==i]@adj<0).any():
            return False
    return True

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
A=slack(np.eye(len(sites),dtype=np.int64)[:,inside])

def boundary(g):
    a,b,h=[tuple(np.cumsum(np.r_[r,0][::-1])[::-1].tolist()) for r in g.reshape(3,6)]
    s=sum(a)+sum(b)+sum(h)
    assert s%7==0
    c=tuple(s//7-i for i in reversed(h))
    h=np.zeros(len(sites),dtype=np.int64)
    for k in range(8):
        h[ix[k,0]]=sum(a[:k])
        h[ix[0,k]]=sum(c[:k])
        h[ix[7-k,k]]=sum(a)+sum(b[:k])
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
    T=np.flatnonzero(s==0)
    E=sp.Matrix(A[T].tolist()) if len(T) else sp.zeros(0,p)
    rows=T[list(E.T.rref()[1])]
    piv=list(E.rref()[1])
    free=[j for j in range(p) if j not in piv]
    K=sp.Matrix(A[np.ix_(rows,piv)].tolist()).inv()
    D=lcm(*(int(x.q) for x in K))
    K=np.array(K*D,dtype=np.int64)
    P=np.zeros((p,len(free)),dtype=np.int64)
    C=np.zeros(p,dtype=np.int64)
    C[piv]=-K@B[rows]
    P[piv]=-K@A[np.ix_(rows,free)]
    P[free]=D*np.eye(len(free),dtype=np.int64)
    assert not (A[T]@P).any() and not (A[T]@C+D*B[T]).any()
    return T,C,P,D

def short_moves(P,D):
    # An interior integer anchor has at least one unit of slack on all
    # nonforced rhombi. These displacements work at EVERY such anchor.
    d=P.shape[1]
    ans=[]
    for z in product(range(-2,3),repeat=d):
        h=P@z
        if not h.any() or (h%D).any():
            continue
        h//=D
        if (A@h>=-1).all():
            ans.append(tuple(h.tolist()))
            if len(ans)==3:
                break
    return ans

def check3(B,C,P,D,need_points):
    R=A@P
    b=A@C+D*B
    M,ind=np.unique(R,axis=0,return_inverse=True)
    rhs=np.full(len(M),2**50,dtype=np.int64)
    np.minimum.at(rhs,ind.ravel(),b)
    I=np.array(list(combinations(range(len(M)),3)))
    x,y,z=M[I].transpose(1,0,2)
    adj=np.stack((np.cross(y,z),np.cross(z,x),np.cross(x,y)),axis=1)
    det=(x*adj[:,0]).sum(axis=1)
    unimod=D==1 and abs(det).max()==1
    if not need_points and unimod:
        return unimod,None,None
    ok=det!=0
    den=abs(det[ok])
    num=(-rhs[I[ok],None]*(adj[ok]*np.sign(det[ok])[:,None,None])).sum(axis=1)
    ok=(num@M.T+den[:,None]*rhs>=0).all(axis=1)
    num,den=num[ok],den[ok]
    assert len(den)>0
    lo=(-((-num)//den[:,None])).min(axis=0)
    hi=(num//den[:,None]).max(axis=0)
    pts=[]
    for v in product(*(range(i,j+1) for i,j in zip(lo,hi))):
        h=C+P@v
        if (h%D).any():
            continue
        h//=D
        if (A@h+B>=0).all():
            pts.append(tuple(h.tolist()))
            if len(pts)==4:
                break
    verts=[]
    if len(pts)==3:
        dif=[]
        for u,t in zip(num,den):
            if verts:
                w=(u*den[0]-num[0]*t).tolist()
                if sp.Matrix(dif+[w]).rank()==len(dif):
                    continue
                dif.append(w)
            verts.append((int(t*D),tuple((t*C+P@u).tolist())))
            if len(verts)==4:
                break
        assert len(verts)==4
    return unimod,pts,verts

hit=None
for d,stop in [(2,start+110),(3,start+278)]:
    stats=Counter()
    examples={}
    unresolved=[]
    for pat in faces(d):
        if time.monotonic()>=stop or hit:
            break
        stats['patterns']+=1
        cc=cone(pat)
        if cc is None:
            stats['strict_impossible']+=1
            continue
        H,z,q,g=cc
        w,B=boundary(g)
        T,C,P,D=hull(B)
        assert P.shape[1]==d,(pat,w,P.shape)
        stats['strict_possible']+=1
        if d==2:
            mv=short_moves(P,D)
            if len(mv)==3:
                stats['all_interior_anchors_force_four']+=1
                examples.setdefault('interior_moves',(pat,w,mv))
            else:
                unresolved.append((pat,w))
            continue
        singleton=q==1 and universal_seed(H,z)
        unimod,pts,verts=check3(B,C,P,D,singleton)
        if singleton and pts and len(pts)==4:
            stats['one_seed_covers_whole_face']+=1
            examples.setdefault('whole_face_seed',(pat,w,pts))
        if unimod:
            stats['all_vertices_integral_for_all_boundaries']+=1
        if not unimod and not singleton:
            unresolved.append((pat,w))
        if pts is not None:
            stats['enumerated_capped_'+str(len(pts))]+=1
            if len(pts)==3:
                assert lr(*w,4)==3
                hit=(pat,w,pts,verts)
    print('dimension',d,'total patterns',len(faces(d)),dict(stats),
          'not universally eliminated',len(unresolved),'first unresolved',unresolved[:3],
          'examples',examples,'counterexample',hit,'elapsed',round(time.monotonic()-start,1),
          flush=True)
    if hit:
        break
```

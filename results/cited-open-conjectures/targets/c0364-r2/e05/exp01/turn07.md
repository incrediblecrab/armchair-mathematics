```python
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from math import lcm
import time
import numpy as np
import sympy as sp
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

start=time.monotonic()
patterns=[(2,j,63) for j in (31,47,55,59,61,62)]
patterns += [(3,j,63) for j in (23,27,29,30,43,45,46)]
patterns += [(3,31,j) for j in (31,47,55,59,61,62)]
patterns += [(3,47,47),(5,22,29)]
patterns=[patterns[-1]]+patterns[:-1]

def lr(a,b,c,cap=4):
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
            if sum(p[I])+sum(p[J])==sum(p[K]) and lr(p[I],p[J],p[K],2)==1:
                R.append(h[I]+h[J]+h[tuple(6-i for i in reversed(K))])
    return np.array(R,dtype=np.int64)
F=horns()
assert len(F)==2042

def rat(x):
    v=[Fraction(float(t)).limit_denominator(100000) for t in x]
    q=lcm(*(t.denominator for t in v))
    assert q<10**8
    return np.array([int(t*q) for t in v],dtype=np.int64),q

def unique(X):
    return np.unique(X,axis=0)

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

def face(pat):
    pos=[6*i+j for i,m in enumerate(pat) for j in range(6) if m>>j&1]
    k=len(pos)
    eye=np.eye(k,dtype=np.int64)
    size=np.array([i%6+1 for i in pos])
    L=eye.copy()
    L[0,0]=7
    L[0,1:]=(-size[1:]*pow(int(size[0]),-1,7))%7
    G=F[:,pos]
    assert G.any(axis=1).all()
    G=unique(G//np.gcd.reduce(abs(G),axis=1)[:,None])
    small=[]
    for v in G[G.sum(axis=1).argsort()]:
        if v.min()>=0 or any((u<=v).all() for u in small):
            continue
        small.append(v)
    H=np.vstack((eye,small))@L
    H=unique(H//np.gcd.reduce(abs(H),axis=1)[:,None])
    sol=linprog(L.sum(axis=0),A_ub=-H,b_ub=-np.ones(len(H)),bounds=(None,None))
    assert sol.success
    z,q=rat(sol.x)
    assert (H@z>=q).all()
    Braw=Bfull[:,pos]
    assert not ((Braw@L)%7).any()
    Bz=(Braw@L)//7
    B=Bz@z
    m,p=A.shape
    sol=linprog(np.r_[np.zeros(p+1),-np.ones(m)],
                A_ub=np.column_stack((-A,-B,np.eye(m))),b_ub=np.zeros(m),
                bounds=[(None,None)]*p+[(1,None)]+[(0,1)]*m)
    assert sol.success
    v,q=rat(sol.x[:p+1])
    y,_=rat(-sol.ineqlin.marginals)
    s=A@v[:p]+B*v[p]
    assert v[p]>=q and s.min()>=0 and y.min()>=0
    assert not (y@A).any() and not (y@Bz).any() and np.array_equal(y>0,s==0)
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
    C=np.zeros((15,k),dtype=np.int64)
    P[piv]=-K@A[np.ix_(rows,free)]
    P[free]=D*np.eye(3,dtype=np.int64)
    C[piv]=-K@Bz[rows]
    R,b=A@P,A@C+D*Bz
    assert not R[T].any() and not b[T].any()
    return pos,L,H,Bz,D,P,C,R,b,free

def vertex_maps(D,P,C,R,b,L):
    Q=unique(np.column_stack((R,b)))
    R,b=Q[:,:3],Q[:,3:]
    I=np.array(list(combinations(np.flatnonzero(R.any(axis=1)),3)))
    x,y,z=R[I].transpose(1,0,2)
    adj=np.stack((np.cross(y,z),np.cross(z,x),np.cross(x,y)),axis=2)
    det=(x*adj[:,:,0]).sum(axis=1)
    ok=det!=0
    den=abs(det[ok])
    num=-(adj[ok]@b[I[ok]])*np.sign(det[ok])[:,None,None]
    V=den[:,None,None]*C+P@num
    denom=D*den
    suspect=(V%denom[:,None,None]).any(axis=(1,2))
    # Sign exclusion uses ordinary positive gaps rather than trace coordinates.
    Linv=7*np.eye(len(L),dtype=int)
    Linv[0]= -L[0]
    Linv[0,0]=1
    assert np.array_equal(Linv@L,7*np.eye(len(L),dtype=int))
    W=(R@num[suspect]+den[suspect,None,None]*b)@Linv
    keep=~((W.max(axis=2)<=0)&W.any(axis=2)).any(axis=1)
    seen=set()
    for M,t in zip(V[suspect][keep],denom[suspect][keep]):
        g=int(np.gcd.reduce(np.r_[t,M.ravel()]))
        M,t=M//g,int(t)//g
        key=t,M.tobytes()
        if key not in seen:
            seen.add(key)
            yield M,t

def phase(E,f):
    k=E.shape[1]
    sol=linprog(np.r_[np.zeros(k),1],A_ub=-np.column_stack((E,np.ones(len(E)))),
                b_ub=-f,bounds=[(None,None)]*k+[(0,None)])
    assert sol.success
    if sol.fun>1e-8:
        y,_=rat(-sol.ineqlin.marginals)
        assert y.min()>=0 and not (y@E).any() and y@f>0
        return False
    return True  # Never discard a feasible point on a numerical decision.

def residues(V,t):
    g=unique(V.T%t)
    a=np.zeros(15,dtype=np.int64)
    todo=[a]
    seen={a.tobytes()}
    while todo:
        r=todo.pop()
        for v in g:
            b=(r+v)%t
            if b.tobytes() not in seen:
                seen.add(b.tobytes())
                todo.append(b)
        if r.any():
            yield r

offsets=np.array(list(product(range(-3,4),repeat=3)),dtype=np.int64)
def deficits(r,t,P,D,free):
    dx=(offsets*t-r[free])@P.T
    dx=dx[((dx%D)==0).all(axis=1)]//D
    dx=dx[((dx+r)%t==0).all(axis=1)]
    assert len(dx)>0
    req=np.maximum(-dx@A.T,0)
    return req,dx

def feasible_gaps(H,W,low,hi):
    ind=np.flatnonzero(hi>=0)
    return np.vstack((H,W,-W[ind])),np.r_[np.ones(len(H),dtype=np.int64),low,-hi[ind]]

def exhaustive(B,D,P,C,R,b,z):
    B=B@z
    C=C@z
    b=b@z
    M,idx=np.unique(R,axis=0,return_inverse=True)
    rhs=np.full(len(M),2**50,dtype=np.int64)
    np.minimum.at(rhs,idx.ravel(),b)
    I=np.array(list(combinations(range(len(M)),3)))
    x,y,u=M[I].transpose(1,0,2)
    adj=np.stack((np.cross(y,u),np.cross(u,x),np.cross(x,y)),axis=1)
    det=(x*adj[:,0]).sum(axis=1)
    ok=det!=0
    den=abs(det[ok])
    num=(-rhs[I[ok],None]*(adj[ok]*np.sign(det[ok])[:,None,None])).sum(axis=1)
    ok=(num@M.T+den[:,None]*rhs>=0).all(axis=1)
    num,den=num[ok],den[ok]
    assert len(den)
    lo=(-((-num)//den[:,None])).min(axis=0)
    hi=(num//den[:,None]).max(axis=0)
    pts=[]
    for u in product(*(range(i,j+1) for i,j in zip(lo,hi))):
        h=C+P@u
        if not (h%D).any() and (A@(h//D)+B>=0).all():
            pts.append(tuple((h//D).tolist()))
            if len(pts)==4:
                break
    vs=[]
    if len(pts)<4:
        dif=[]
        for u,t in zip(num,den):
            if vs:
                d=(u*den[0]-num[0]*t).tolist()
                if sp.Matrix(dif+[d]).rank()==len(dif):
                    continue
                dif.append(d)
            vs.append((int(t*D),tuple((t*C+P@u).tolist())))
            if len(vs)==4:
                break
        assert len(vs)==4
    return pts,vs

stats=Counter()
facecounts=Counter()
examples={}
hit=None
for pat in patterns:
    if time.monotonic()-start>266 or hit:
        break
    pos,L,H,Bz,D,P,C,R,b,free=face(pat)
    unresolved=0
    before=stats.copy()
    for V,t in vertex_maps(D,P,C,R,b,L):
        if time.monotonic()-start>273 or hit:
            unresolved+=1
            break
        W=A@V+t*Bz
        base=np.zeros(len(W),dtype=np.int64)
        inf=np.full(len(W),-1,dtype=np.int64)
        if not phase(*feasible_gaps(H,W,base,inf)):
            stats['empty_vertex_regions']+=1
            continue
        stats['possible_fractional_maps']+=1
        for r in residues(V,t):
            low0=(A@r)%t
            req,dx=deficits(r,t,P,D,free)
            # If four displacements work at lower slack bounds, they work
            # after *every* allowed boundary change. The change in vertices
            # is integral in a fixed residue class. Unlike a generic-chamber
            # test, zero slack is allowed on every chamber wall.
            stack=[(low0,inf)]
            nodes=0
            open_leaf=False
            while stack and nodes<65 and time.monotonic()-start<275:
                low,hi=stack.pop()
                nodes+=1
                if ((req<=low).all(axis=1)).sum()>=4:
                    stats['four_by_slack_translation']+=1
                    continue
                E,f=feasible_gaps(H,W,low,hi)
                if not phase(E,f):
                    stats['empty_by_exact_dual']+=1
                    continue
                # Strengthen each relevant slack by exact LP duality followed
                # by rounding up in its known residue modulo t.
                avail=((hi<0)|(req<=hi)).all(axis=1)
                useful=np.flatnonzero((req[avail]>low).any(axis=0))
                low=low.copy()
                for j in useful:
                    sol=linprog(W[j],A_ub=-E,b_ub=-f,bounds=(None,None))
                    assert sol.success
                    y,q=rat(-sol.ineqlin.marginals)
                    assert y.min()>=0 and np.array_equal(y@E,q*W[j])
                    v=int(y@f)-q*int(low0[j])
                    low[j]=max(low[j],int(low0[j])+t*(-((-v)//(q*t))))
                    if ((req<=low).all(axis=1)).sum()>=4:
                        break
                if ((req<=low).all(axis=1)).sum()>=4:
                    stats['four_after_LP_rounding']+=1
                    continue
                if ((hi>=0)&(low>hi)).any():
                    stats['empty_after_rounding']+=1
                    continue
                if avail.sum()<4:
                    open_leaf=True
                    break
                miss=np.maximum(req[avail]-low,0)
                bad=miss.any(axis=1)
                best=miss[bad][np.argmin((miss[bad]>0).sum(axis=1)*1000+miss[bad].sum(axis=1))]
                j=int(np.flatnonzero(best)[0])
                u=int(low[j])+t*((int(best[j])+t-1)//t)
                assert hi[j]<0 or u<=hi[j]
                hi1=hi.copy()
                hi1[j]=u-t
                lo1=low.copy()
                lo1[j]=u
                stack.extend([(lo1,hi),(low,hi1)])
            if stack or open_leaf:
                unresolved+=1
                stats['open_residue_regions']+=1
                # Check the cheapest integral example in the unresolved leaf.
                # MILP is only a witness proposer, never an emptiness oracle.
                E,f=feasible_gaps(H,W,low,hi)
                K,k=len(r),len(pos)
                eq=np.column_stack((V%t,-t*np.eye(K,dtype=int)))
                M=np.vstack((np.pad(E,((0,0),(0,K))),eq))
                sol=milp(np.r_[L.sum(axis=0),np.zeros(K)],integrality=np.ones(k+K),
                         bounds=Bounds(-np.inf,np.inf),
                         constraints=LinearConstraint(M,np.r_[f,r],np.r_[np.full(len(f),np.inf),r]),
                         options={'time_limit':1.})
                if sol.x is not None:
                    z=np.rint(sol.x[:k]).astype(np.int64)
                    assert (E@z>=f).all() and np.array_equal((V@z)%t,r)
                    g=np.zeros(18,dtype=np.int64)
                    g[pos]=L@z
                    assert (F@g>0).all()
                    w,B=boundary(g)
                    assert np.array_equal(Bz@z,B)
                    pts,vs=exhaustive(Bz,D,P,C,R,b,z)
                    stats['open_leaf_samples_capped_'+str(len(pts))]+=1
                    examples.setdefault('sample',(pat,w,t,tuple((V@z).tolist()),pts))
                    if len(pts)==3:
                        assert lr(*w,4)==3
                        hit=(pat,w,pts,vs)
                        break
            else:
                stats['covered_residue_regions']+=1
        if hit:
            break
    facecounts['unfinished' if unresolved else 'entire_face_covered']+=1
    print('pattern',pat,'remaining residue regions',unresolved,'counts',dict(stats-before),
          'elapsed',round(time.monotonic()-start,1),flush=True)
print('Dimension-three fractional-vertex boundary sieve:',dict(facecounts),dict(stats),
      'sampled open leaf',examples.get('sample'),'counterexample',hit,flush=True)
```

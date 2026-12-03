```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import comb, gcd, lcm
import time
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=time.monotonic()
sites=[(i,j) for i in range(8) for j in range(8-i)]
ix={z:i for i,z in enumerate(sites)}
inside=[i for i,(u,v) in enumerate(sites) if min(u,v,7-u-v)>0]
rh=[]
for (a,b),(c,d) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for u,v in sites:
        Q=[(u+a,v+b),(u+c,v+d),(u,v),(u+a+c,v+b+d)]
        if all(z in ix for z in Q):
            rh.append([ix[z] for z in Q])
rh=np.array(rh)
def slack(h):
    return h[rh[:,0]]+h[rh[:,1]]-h[rh[:,2]]-h[rh[:,3]]
Af=slack(np.eye(36,dtype=np.int64))
A=Af[:,inside]
Ap,An=(A>0).astype(np.int64),(A<0).astype(np.int64)
edge=np.array([[ix[k,0] for k in range(8)],[ix[7-k,k] for k in range(8)],[ix[0,k] for k in range(8)]])
eq=[]
for p in inside:
    I=np.flatnonzero((rh[:,:2]==p).any(axis=1))
    other=np.where(rh[I,0]==p,rh[I,1],rh[I,0])
    dx=np.array([sites[j] for j in other])-sites[p]
    for v in (dx[:,0],dx[:,1],dx.sum(axis=1)):
        a,b=I[v>0],I[v<0]
        assert np.array_equal(Af[a].sum(axis=0),Af[b].sum(axis=0))
        eq.extend([tuple(a)+tuple(b),tuple(b)+tuple(a)])
eq=np.array(eq)
J,X,Y,Z=np.vstack((eq[:,[0,2,3,1]],eq[:,[1,2,3,0]])).T

def lr(a,b,c,cap=2):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    tab={}
    used=[0]*len(b)
    def go(t,n):
        if t==len(cells):
            return 1
        i,j=cells[t]
        z=0
        for k in range(tab.get((i-1,j),-1)+1,min(i,tab.get((i,j+1),len(b)-1))+1):
            if used[k]==b[k] or (k and used[k]>=used[k-1]):
                continue
            tab[i,j]=k
            used[k]+=1
            z+=go(t+1,n-z)
            del tab[i,j]
            used[k]-=1
            if z==n:
                break
        return z
    return go(0,cap)
F=[]
for j in range(1,7):
    S=list(combinations(range(7),j))
    w={I:tuple(reversed([u-i for i,u in enumerate(I)])) for I in S}
    h={I:tuple(7*sum(i<k for i in I)-j*k for k in range(1,7)) for I in S}
    for I,G,K0 in product(S,repeat=3):
        if sum(w[I])+sum(w[G])==sum(w[K0]) and lr(w[I],w[G],w[K0])==1:
            F.append(h[I]+h[G]+h[tuple(6-i for i in reversed(K0))])
F=np.array(F,dtype=np.int64)
assert len(F)==2042

def rat(x):
    v=[Fraction(float(z)).limit_denominator(10000) for z in x]
    q=lcm(*(z.denominator for z in v))
    assert q<10**8
    return np.array([int(z*q) for z in v],dtype=np.int64),q
def uq(X):
    X=np.ascontiguousarray(X)
    return X[np.unique(X.view(np.dtype((np.void,X.dtype.itemsize*X.shape[1]))),return_index=True)[1]]
def sample(G):
    if (G.max(axis=1)<=0).any():
        return None
    k=G.shape[1]
    M=G[G.min(axis=1)<0]
    if not len(M) or M.sum(axis=1).min()>0:
        return np.ones(k,dtype=np.int64)
    M=np.vstack((uq(M//np.gcd.reduce(abs(M),axis=1)[:,None]),np.eye(k,dtype=np.int64)))
    so=linprog(np.r_[np.zeros(k),1],A_ub=-np.column_stack((M,np.ones(len(M)))),
               b_ub=-np.ones(len(M)),bounds=[(None,None)]*k+[(0,None)])
    assert so.success
    if so.fun>.5:
        y,_=rat(-so.ineqlin.marginals)
        assert y.min()>=0 and y.max()>0 and not (y@M).any()
        return None
    x,q=rat(so.x[:k])
    assert (M@x>=q).all() and (G@x>0).all()
    return x
def boundary(g):
    a,b,w=[np.cumsum(np.r_[v,0][::-1])[::-1] for v in g.reshape(3,6)]
    t=sum(a)+sum(b)+sum(w)
    assert t%7==0
    c=t//7-w[::-1]
    v=np.zeros(36,dtype=np.int64)
    for E,part,z in zip(edge,(a,b,c),(0,sum(a),0)):
        v[E]=z+np.r_[0,np.cumsum(part)]
    return Af@v
Bfull=np.stack([boundary(r) for r in 7*np.eye(18,dtype=np.int64)],axis=1)

def lattice(B0,x):
    # A single rational primal/dual pair identifies every universally tight
    # row. This also handles the cases where zero-gap propagation stopped early.
    B=B0@x
    sol=linprog(np.r_[np.zeros(16),-np.ones(63)],
                A_ub=np.column_stack((-A,-B,np.eye(63))),b_ub=np.zeros(63),
                bounds=[(None,None)]*15+[(1,None)]+[(0,1)]*63)
    assert sol.success
    v,q=rat(sol.x[:16])
    y,_=rat(-sol.ineqlin.marginals)
    s=A@v[:15]+B*v[15]
    assert v[15]>=q and s.min()>=0 and y.min()>=0
    assert not (y@A).any() and not (y@B0).any() and np.array_equal(y>0,s==0)
    E=sp.Matrix(A[s==0].tolist())
    N=sp.Matrix.hstack(*E.nullspace())
    free=[j for j in range(15) if j not in E.rref()[1]]
    assert all(v.q==1 for v in N)
    P=np.array(N,dtype=np.int64)
    assert np.array_equal(P[free],np.eye(len(free),dtype=int))
    return P

@lru_cache(maxsize=7)
def plans(n,d):
    out=[]
    for h in range(1,d+1):
        I=np.array(list(combinations(range(n-1,-1,-1),h)),dtype=np.int16)[::-1,::-1].copy()
        tabs=np.array([[comb(i,j) if i>=j else 0 for i in range(n)]
                       for j in range(h+1)],dtype=np.int32)
        sub=np.zeros(I.shape,dtype=np.int32)
        for j in range(h):
            for u in range(h):
                if u!=j:
                    sub[:,j]+=tabs[1+u-(u>j),I[:,u]]
        out.append((I,sub))
    return out

@lru_cache(maxsize=400)
def residues(key,d):
    B=np.frombuffer(key,dtype=np.int64).reshape(-1,d)
    assert d==6 and abs(B).max()<=6
    last=np.ones(1,dtype=np.int64)
    for h,(I,sub) in enumerate(plans(len(B),d),1):
        cur=np.zeros(len(I),dtype=np.int64)
        for j in range(h):
            cur+=(-1)**(h-1+j)*B[I[:,j],h-1]*last[sub[:,j]]
        last=cur
    rows=set()
    for det in np.unique(abs(last)):
        t=int(det)
        if t<=2:
            continue
        M=B[I[abs(last)==t]]
        adj=np.rint(t*np.linalg.inv(M)).astype(np.int64)
        assert np.array_equal(M@adj,t*np.broadcast_to(np.eye(d,dtype=int),M.shape))
        adj%=t
        cyclic=np.gcd(np.gcd.reduce(adj,axis=1),t)==1
        hit=cyclic.any(axis=1)
        V=set()
        if hit.any():
            U=adj[hit][np.arange(hit.sum()),:,cyclic[hit].argmax(axis=1)]
            for u in np.unique(U,axis=0):
                V.update(map(tuple,(np.arange(1,t)[:,None]*u)%t))
        for G in np.unique(adj[~hit],axis=0):
            gens=np.unique(G.T,axis=0)
            a=np.zeros(d,dtype=np.int64)
            todo,seen=[a],{tuple(a)}
            while todo:
                a=todo.pop()
                for z in gens:
                    v=(a+z)%t
                    j=tuple(v)
                    if j not in seen:
                        seen.add(j)
                        todo.append(v)
            assert len(seen)==t
            V.update(seen)
        for v in V:
            g=gcd(t,*map(int,v))
            if t//g>2:
                rows.add((t//g,tuple(int(i)//g for i in v)))
    return tuple(rows)

loc={sites[j]:i for i,j in enumerate(inside)}
sym=[]
for pm in permutations(range(3)):
    f=[]
    for j in inside:
        a,b=sites[j]
        v=(a,b,7-a-b)
        f.append(loc[v[pm[0]],v[pm[1]]])
    sym.append(f)
sym=np.array(sym)
def bits(x):
    return int.from_bytes(np.packbits(x,bitorder='little').tobytes(),'little')
@lru_cache(maxsize=90000)
def rankcut(mask):
    ids=[j for j in range(63) if mask>>j&1]
    M=A.T.copy()%65537
    k,piv=0,[]
    for j in ids:
        nz=np.flatnonzero(M[k:,j])
        if not len(nz):
            continue
        i=k+int(nz[0])
        M[[k,i]]=M[[i,k]]
        v=M[k]*pow(int(M[k,j]),-1,65537)%65537
        M=(M-M[:,j,None]*v)%65537
        M[k]=v
        piv.append(j)
        k+=1
        if k==15:
            return True,tuple(j for i,j in enumerate(piv) if np.count_nonzero(M[i,ids])==1)
    cuts=M[k:]!=0
    return False,tuple(np.flatnonzero(cuts[cuts.sum(axis=1).argmin()]).tolist())

INF=10000
def prop(lo,hi,s,t):
    lo,hi=lo.copy(),hi.copy()
    last=None
    while True:
        m=bits(lo==0)
        if m!=last:
            if m.bit_count()<15:
                return None
            ok,co=rankcut(m)
            if not ok:
                return None
            if co:
                hi[list(co)]=0
            last=m
        ll,hh=lo.copy(),hi.copy()
        np.maximum.at(ll,J,np.where(hi[Z]==INF,-INF,lo[X]+lo[Y]-hi[Z]))
        np.minimum.at(hh,J,np.where((hi[X]==INF)|(hi[Y]==INF),INF,hi[X]+hi[Y]-lo[Z]))
        ll+=(s-ll)%t
        hh=np.where(hh==INF,INF,hh-(hh-s)%t)
        if (ll>hh).any():
            return None
        ll=np.minimum(ll,6*t+s)
        hh=np.where(hh>6*t+s,INF,hh)
        if np.array_equal(ll,lo) and np.array_equal(hh,hi):
            return ll,hh
        lo,hi=ll,hh

def extra(t,r,lo,known,rad=3):
    f=(A@r-lo)//t
    assert np.array_equal(f*t,A@r-lo)
    todo=[(np.full(15,-rad,dtype=int),np.full(15,rad+1,dtype=int))]
    for _ in range(3000):
        if not todo or len(known)>=4:
            break
        L,U=todo.pop()
        while True:
            d=Ap@U-An@L-f
            if d.min()<0:
                break
            ll=np.maximum(L,np.where(Ap,U[None,:]-d[:,None],-1000).max(axis=0))
            uu=np.minimum(U,np.where(An,L[None,:]+d[:,None],1000).min(axis=0))
            if (ll>uu).any():
                break
            if np.array_equal(ll,L) and np.array_equal(uu,U):
                ids=np.flatnonzero(U>L)
                if len(ids):
                    j=ids[(U-L)[ids].argmin()]
                    k=int((U[j]+L[j])//2)
                    l1,u1=L.copy(),U.copy()
                    l1[j],u1[j]=k+1,k
                    todo.extend([(l1,U),(L,u1)])
                else:
                    v=t*L-r
                    assert (lo+A@v>=0).all()
                    known.add(tuple(v.tolist()))
                break
            L,U=ll,uu
    return known

K=3
def var(j,k):
    assert 1<=k<=K
    return int(j)*K+int(k)
@lru_cache(None)
def templates(delta):
    return [(i,j,c+1,min(K,i+j+delta-c))
            for i in range(K+1) for j in range(K+1) for c in range(K) if i+j+delta>c]
def strong(t,r,s,root,V,Q):
    low,high=root
    cl=[]
    for j in range(63):
        for k in range(1,K+1):
            if k>1: cl.append([-var(j,k),var(j,k-1)])
            if s[j]+t*k<=low[j]: cl.append([var(j,k)])
            if s[j]+t*k>high[j]: cl.append([-var(j,k)])
    for a,b,c,d in eq:
        v=int(s[a]+s[b]-s[c]-s[d])
        assert v%t==0
        for i,j,h,k in templates(v//t):
            z=[var(c,h),var(d,k)]
            if i: z.append(-var(a,i))
            if j: z.append(-var(b,j))
            cl.append(z)
    ok=(Q<=high).all(axis=1)
    V,Q=V[ok],Q[ok]
    q=np.maximum((Q-s+t-1)//t,0)
    top=63*K
    mv=[]
    for row in q:
        if row.max()>K: continue
        top+=1
        ids=np.flatnonzero((s+t*row>low)&(row>0))
        cl.append([top]+[-var(i,int(row[i])) for i in ids])
        mv.append(top)
    if len(mv)>3:
        cl.extend(CardEnc.atmost(lits=mv,bound=3,top_id=top,encoding=EncType.seqcounter).clauses)
    with Solver(name='g3',bootstrap_with=cl) as sat:
        for _ in range(600):
            if not sat.solve(): return 'SAT_closed'
            k=(np.array(sat.get_model()[:63*K]).reshape(63,K)>0).sum(axis=1)
            lo=np.maximum(low,s+t*k)
            hi=np.minimum(high,np.where(k==K,INF,s+t*k))
            ok,cut=rankcut(bits(lo==0))
            if not ok:
                sat.add_clause([-var(j,1) for j in cut if s[j]==0])
                continue
            got=np.flatnonzero((Q<=lo).all(axis=1))[:4]
            ws=extra(t,r,lo,{tuple(V[i].tolist()) for i in got})
            if len(ws)>=4:
                W=np.array(sorted(ws)[:4],dtype=np.int64)
                assert ((W+r)%t==0).all() and (lo+W@A.T>=0).all()
                u=np.maximum((-((W@A.T).min(axis=0))-s+t-1)//t,0)
                ids=np.flatnonzero(s+t*u>low)
                assert (u[ids]<=K).all()
                sat.add_clause([-var(i,int(u[i])) for i in ids])
                continue
            I=np.flatnonzero(hi<INF)
            E,f=np.vstack((Af,-Af[I])),np.r_[lo,-hi[I]]
            so=linprog(np.r_[np.zeros(36),1],A_ub=-np.column_stack((E,np.ones(len(E)))),
                       b_ub=-f,bounds=[(None,None)]*36+[(0,None)])
            assert so.success
            if so.fun>1e-8:
                y,_=rat(-so.ineqlin.marginals)
                assert y.min()>=0 and not (y@E).any() and y@f>0
                clause=[-var(j,k[j]) for j in np.flatnonzero(y[:63]) if lo[j]>low[j]]
                clause.extend(var(j,k[j]+1) for j in I[y[63:]!=0] if hi[j]<high[j])
                sat.add_clause(clause)
                continue
            return 'open'
    return 'open'

@lru_cache(None)
def check(t,r0):
    r=np.array(r0,dtype=np.int64)
    s=(A@r)%t
    root=prop(s,np.full(63,INF,dtype=np.int64),s,t)
    if root is None: return 'not_vertex'
    ids=np.flatnonzero(r)
    V=np.tile(-r,(1<<len(ids),1))
    V[:,ids]+=t*((np.arange(len(V))[:,None]>>np.arange(len(ids)))&1)
    Q=np.maximum(-(V@A.T),0).astype(np.int16)
    todo=[root]
    nodes=0
    while todo:
        nodes+=1
        if nodes>50: break
        lo,hi=todo.pop()
        if ((Q<=lo).all(axis=1)).sum()>=4: continue
        pp=Q[(Q<=hi).all(axis=1)]
        if len(pp)<4: break
        miss=np.maximum(pp-lo,0)
        miss=miss[miss.any(axis=1)]
        m=miss[((miss>0).sum(axis=1)*100+miss.sum(axis=1)).argmin()]
        j=int(np.flatnonzero(m)[0])
        u=int(lo[j])+t*((int(m[j])+t-1)//t)
        assert lo[j]<u<=hi[j]
        l1,h1=lo.copy(),hi.copy()
        l1[j],h1[j]=u,u-t
        for lb,ub in [(l1,hi),(lo,h1)]:
            nxt=prop(lb,ub,s,t)
            if nxt is not None: todo.append(nxt)
    else:
        return 'quick_closed'
    return strong(t,r,s,root,V,Q)

def cost(m):
    q=[0]+[k for k in range(1,7) if m>>(k-1)&1]+[7]
    return sum(comb(j-i,2) for i,j in zip(q,q[1:]))
cs=list(map(cost,range(64)))
def dual(m): return int(f'{m:06b}'[::-1],2)
pats=[p for p in combinations_with_replacement(range(1,64),3)
      if sum(cs[m] for m in p)==9 and p<=tuple(sorted(map(dual,p)))]
stats=Counter()
seen=set()
opened=[]
largest=(0,None)
for idx,pat in enumerate(pats):
    if time.monotonic()-start>276: break
    pos=[6*i+j for i,m in enumerate(pat) for j in range(6) if m>>j&1]
    x=sample(F[:,pos])
    if x is None:
        stats['strict_impossible']+=1
        continue
    P=lattice(Bfull[:,pos],x)
    assert P.shape==(15,6),(pat,P.shape)
    R=A@P
    R=R[R.any(axis=1)]
    N=np.unique(R*np.sign(R[np.arange(len(R)),(R!=0).argmax(axis=1)])[:,None],axis=0)
    cnt=comb(len(N),6)
    if cnt>largest[0]: largest=(cnt,pat)
    ok=True
    for t,v in residues(N.tobytes(),6):
        r=min(map(tuple,((P@v)%t)[sym].tolist()))
        key=t,r
        z=check(t,r)
        if key not in seen:
            stats[z]+=1
            seen.add(key)
        if z=='open':
            ok=False
            if len(opened)<12: opened.append((pat,t,r))
    stats['closed_patterns' if ok else 'open_patterns']+=1
    if (idx+1)%300==0:
        print('through',idx+1,'stats',dict(stats),'seconds',round(time.monotonic()-start,1),flush=True)
done=sum(stats[j] for j in ('closed_patterns','open_patterns','strict_impossible'))
print('Rank-seven exact dimension-six vertex sieve, no partition size bound:',
      done,'of',len(pats),'next',pats[done:done+1],'stats',dict(stats),
      'largest basis set',largest,'unresolved residues',opened,
      'elapsed',round(time.monotonic()-start,1),flush=True)
```

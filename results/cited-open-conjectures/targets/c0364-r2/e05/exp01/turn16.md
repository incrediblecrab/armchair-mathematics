```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter
from math import comb, gcd, lcm
from fractions import Fraction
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
pairs={tuple(Af[i]+Af[j]):(i,j) for i,j in combinations(range(63),2)}
gap=[]
for E in [[ix[k,0] for k in range(8)],[ix[7-k,k] for k in range(8)],[ix[0,k] for k in range(8)]]:
    for j in range(1,7):
        z=np.zeros(36,dtype=int)
        z[E[j-1]],z[E[j]],z[E[j+1]]=-1,2,-1
        gap.append(pairs[tuple(z)])
gap=np.array(gap)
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

def cost(m):
    q=[0]+[k for k in range(1,7) if m>>(k-1)&1]+[7]
    return sum(comb(j-i,2) for i,j in zip(q,q[1:]))
cs=list(map(cost,range(64)))
def dual(m):
    return int(f'{m:06b}'[::-1],2)
def patterns(d):
    return [p for p in combinations_with_replacement(range(1,64),3)
            if sum(cs[m] for m in p)==15-d and p<=tuple(sorted(map(dual,p)))]

def lattice(pat):
    zero=[not (m>>j&1) for m in (pat[0],pat[1],dual(pat[2])) for j in range(6)]
    T=np.zeros(63,dtype=bool)
    T[gap[zero].ravel()]=True
    while True:
        n=T.sum()
        T[eq[T[eq[:,0]]&T[eq[:,1]],2:].ravel()]=True
        if n==T.sum():
            break
    E=sp.Matrix(A[T].tolist()) if T.any() else sp.zeros(0,15)
    free=[j for j in range(15) if j not in E.rref()[1]]
    N=sp.Matrix.hstack(*E.nullspace())
    assert all(v.q==1 for v in N)
    P=np.array(N,dtype=np.int64)
    assert np.array_equal(P[free],np.eye(len(free),dtype=int)) and not (A[T]@P).any()
    return P

@lru_cache(maxsize=6)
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

@lru_cache(maxsize=500)
def denominators(key,d):
    B=np.frombuffer(key,dtype=np.int64).reshape(-1,d)
    assert d<=6 and abs(B).max()<=6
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
                V.update(tuple(v) for v in (np.arange(1,t)[:,None]*u)%t)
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
@lru_cache(maxsize=60000)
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
        mask=bits(lo==0)
        if mask!=last:
            if mask.bit_count()<15:
                return None
            ok,co=rankcut(mask)
            if not ok:
                return None
            if co:
                hi[list(co)]=0
            last=mask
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

def offsets(t,r,lo,known,rad=2,limit=800):
    # Integer candidates are floor(vertex)+k; A*k >= (A*r-lo)/t.
    assert not ((A@r-lo)%t).any()
    f=(A@r-lo)//t
    stack=[(np.full(15,-rad,dtype=int),np.full(15,rad+1,dtype=int))]
    ans=set(known)
    nodes=0
    while stack and len(ans)<4 and nodes<limit:
        L,U=stack.pop()
        nodes+=1
        while True:
            delta=Ap@U-An@L-f
            if delta.min()<0:
                break
            ll=np.maximum(L,np.where(Ap,U[None,:]-delta[:,None],-1000).max(axis=0))
            uu=np.minimum(U,np.where(An,L[None,:]+delta[:,None],1000).min(axis=0))
            if (ll>uu).any():
                break
            if np.array_equal(ll,L) and np.array_equal(uu,U):
                ids=np.flatnonzero(U>L)
                if len(ids):
                    j=ids[(U-L)[ids].argmin()]
                    k=int((U[j]+L[j])//2)
                    l1,u1=L.copy(),U.copy()
                    l1[j],u1[j]=k+1,k
                    stack.extend([(l1,U),(L,u1)])
                else:
                    v=t*L-r
                    assert (lo+A@v>=0).all()
                    ans.add(tuple(map(int,v)))
                break
            L,U=ll,uu
    return ans

def dualvec(x):
    v=[Fraction(float(z)).limit_denominator(10000) for z in x]
    q=lcm(*(z.denominator for z in v))
    assert q<10**8
    return np.array([int(z*q) for z in v],dtype=np.int64),q

K=3
def var(j,k):
    assert 1<=k<=K
    return int(j)*K+int(k)
@lru_cache(None)
def templates(delta):
    return [(i,j,c+1,min(K,i+j+delta-c))
            for i in range(K+1) for j in range(K+1) for c in range(K) if i+j+delta>c]

satstats=Counter()
def strong(t,r,s,root,V,Q):
    low,high=root
    cl=[]
    for j in range(63):
        for k in range(1,K+1):
            if k>1:
                cl.append([-var(j,k),var(j,k-1)])
            if s[j]+t*k<=low[j]:
                cl.append([var(j,k)])
            if s[j]+t*k>high[j]:
                cl.append([-var(j,k)])
    for a,b,c,d in eq:
        v=int(s[a]+s[b]-s[c]-s[d])
        assert v%t==0
        for i,j,h,k in templates(v//t):
            z=[var(c,h),var(d,k)]
            if i:
                z.append(-var(a,i))
            if j:
                z.append(-var(b,j))
            cl.append(z)
    ok=(Q<=high).all(axis=1)
    V,Q=V[ok],Q[ok]
    q=np.maximum((Q-s+t-1)//t,0)
    top=63*K
    mv=[]
    for row in q:
        if row.max()>K:
            continue
        top+=1
        ids=np.flatnonzero((s+t*row>low)&(row>0))
        cl.append([top]+[-var(i,int(row[i])) for i in ids])
        mv.append(top)
    if len(mv)>3:
        cl.extend(CardEnc.atmost(lits=mv,bound=3,top_id=top,encoding=EncType.seqcounter).clauses)
    with Solver(name='g3',bootstrap_with=cl) as sat:
        for iteration in range(500):
            if not sat.solve():
                return 'SAT_closed'
            model=sat.get_model()
            k=(np.array(model[:63*K]).reshape(63,K)>0).sum(axis=1)
            lo=np.maximum(low,s+t*k)
            hi=np.minimum(high,np.where(k==K,INF,s+t*k))
            ok,cut=rankcut(bits(lo==0))
            if not ok:
                sat.add_clause([-var(j,1) for j in cut if s[j]==0])
                satstats['rank_cuts']+=1
                continue
            got=np.flatnonzero((Q<=lo).all(axis=1))
            known={tuple(map(int,V[i])) for i in got[:4]}
            ws=offsets(t,r,lo,known)
            if len(ws)>=4:
                W=np.array(sorted(ws)[:4],dtype=np.int64)
                assert ((W+r)%t==0).all() and (lo+W@A.T>=0).all()
                u=np.maximum((-((W@A.T).min(axis=0))-s+t-1)//t,0)
                ids=np.flatnonzero(s+t*u>low)
                assert (u[ids]<=K).all()
                sat.add_clause([-var(i,int(u[i])) for i in ids])
                satstats['four_cuts']+=1
                continue
            I=np.flatnonzero(hi<INF)
            E,f=np.vstack((Af,-Af[I])),np.r_[lo,-hi[I]]
            sol=linprog(np.r_[np.zeros(36),1],
                        A_ub=-np.column_stack((E,np.ones(len(E)))),b_ub=-f,
                        bounds=[(None,None)]*36+[(0,None)])
            assert sol.success
            if sol.fun>1e-8:
                y,_=dualvec(-sol.ineqlin.marginals)
                assert y.min()>=0 and not (y@E).any() and y@f>0
                clause=[-var(j,k[j]) for j in np.flatnonzero(y[:63]) if lo[j]>low[j]]
                clause.extend(var(j,k[j]+1) for j in I[y[63:]!=0] if hi[j]<high[j])
                sat.add_clause(clause)
                satstats['dual_cuts']+=1
                continue
            ll=lo.copy()
            for j in np.flatnonzero(hi>lo):
                sol=linprog(Af[j],A_ub=-E,b_ub=-f,bounds=(None,None))
                assert sol.success
                y,q0=dualvec(-sol.ineqlin.marginals)
                assert y.min()>=0 and np.array_equal(y@E,q0*Af[j])
                w=int(y@f)-q0*int(s[j])
                ll[j]=max(ll[j],int(s[j])+t*(-((-w)//(t*q0))))
            if not (ll>hi).any() and len(offsets(t,r,ll,known,3,3000))<4:
                return 'open'
            clause=[-var(j,k[j]) for j in range(63) if lo[j]>low[j]]
            clause.extend(var(j,k[j]+1) for j in range(63) if hi[j]<high[j])
            sat.add_clause(clause)
            satstats['box_cuts']+=1
    return 'open'

@lru_cache(None)
def check(t,r0):
    r=np.array(r0,dtype=np.int64)
    s=(A@r)%t
    root=prop(s,np.full(63,INF,dtype=np.int64),s,t)
    if root is None:
        return 'not_vertex'
    ids=np.flatnonzero(r)
    V=np.tile(-r,(1<<len(ids),1))
    V[:,ids]+=t*((np.arange(len(V))[:,None]>>np.arange(len(ids)))&1)
    Q=np.maximum(-(V@A.T),0).astype(np.int16)
    todo=[root]
    nodes=0
    while todo:
        nodes+=1
        if nodes>50:
            break
        lo,hi=todo.pop()
        if ((Q<=lo).all(axis=1)).sum()>=4:
            continue
        possible=Q[(Q<=hi).all(axis=1)]
        if len(possible)<4:
            break
        miss=np.maximum(possible-lo,0)
        miss=miss[miss.any(axis=1)]
        m=miss[((miss>0).sum(axis=1)*100+miss.sum(axis=1)).argmin()]
        j=int(np.flatnonzero(m)[0])
        u=int(lo[j])+t*((int(m[j])+t-1)//t)
        assert lo[j]<u<=hi[j]
        l1,h1=lo.copy(),hi.copy()
        l1[j],h1[j]=u,u-t
        for lb,ub in [(l1,hi),(lo,h1)]:
            nxt=prop(lb,ub,s,t)
            if nxt is not None:
                todo.append(nxt)
    else:
        return 'quick_closed'
    return strong(t,r,s,root,V,Q)

for d in (5,6):
    stats=Counter()
    seen=set()
    opened=[]
    for idx,pat in enumerate(patterns(d)):
        if time.monotonic()-start>275:
            break
        P=lattice(pat)
        h=P.shape[1]
        assert 1<=h<=6
        R=A@P
        R=R[R.any(axis=1)]
        N=np.unique(R*np.sign(R[np.arange(len(R)),(R!=0).argmax(axis=1)])[:,None],axis=0)
        if comb(len(N),h)>1200000:
            stats['basis_budget']+=1
            opened.append((pat,'basis_budget',comb(len(N),h)))
            continue
        ok=True
        for t,v in denominators(N.tobytes(),h):
            r=min(map(tuple,((P@v)%t)[sym].tolist()))
            z=check(t,r)
            if (t,r) not in seen:
                stats[z]+=1
                seen.add((t,r))
            if z=='open':
                ok=False
                if len(opened)<12:
                    opened.append((pat,t,r))
        stats['closed_patterns' if ok else 'open_patterns']+=1
        if (idx+1)%500==0:
            print('target',d,'index',idx+1,'stats',dict(stats),'SAT cuts',dict(satstats),
                  'seconds',round(time.monotonic()-start,1),flush=True)
    done=sum(stats[j] for j in ('closed_patterns','open_patterns','basis_budget'))
    print('target',d,'completed',done,'of',len(patterns(d)),'stats',dict(stats),
          'open cases',opened,'SAT cuts',dict(satstats),'seconds',round(time.monotonic()-start,1),
          flush=True)
    if done<len(patterns(d)):
        break
```

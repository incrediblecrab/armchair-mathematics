```python
from itertools import permutations
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import lcm
import time
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=time.monotonic()
sites=[(i,j) for i in range(8) for j in range(8-i)]
ix={a:i for i,a in enumerate(sites)}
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
Af=slack(np.eye(len(sites),dtype=np.int64))
A=Af[:,inside]
eqs=[]
for p in inside:
    I=np.flatnonzero((rh[:,:2]==p).any(axis=1))
    other=np.where(rh[I,0]==p,rh[I,1],rh[I,0])
    dx=np.array([sites[j] for j in other])-sites[p]
    for v in (dx[:,0],dx[:,1],dx.sum(axis=1)):
        a,b=I[v>0],I[v<0]
        assert len(a)==len(b)==2 and np.array_equal(Af[a].sum(axis=0),Af[b].sum(axis=0))
        eqs.extend([tuple(a)+tuple(b),tuple(b)+tuple(a)])
eqs=np.array(eqs)
J,X,Y,Z=np.vstack((eqs[:,[0,2,3,1]],eqs[:,[1,2,3,0]])).T

def bits(b):
    return int.from_bytes(np.packbits(b,bitorder='little').tobytes(),'little')
@lru_cache(maxsize=60000)
def rankcut(mask):
    ids=[j for j in range(63) if mask>>j&1]
    # Reduce all original normals simultaneously. If rank <15 one remaining
    # transformed row gives a hyperplane containing all proposed zero rows.
    p=65537
    M=A.T.copy()%p
    piv=[]
    k=0
    for j in ids:
        nz=np.flatnonzero(M[k:,j])
        if not len(nz):
            continue
        i=k+int(nz[0])
        M[[k,i]]=M[[i,k]]
        v=M[k]*pow(int(M[k,j]),-1,p)%p
        M=(M-M[:,j,None]*v)%p
        M[k]=v
        piv.append(j)
        k+=1
        if k==15:
            break
    if k==15:
        return True,tuple(j for i,j in enumerate(piv) if np.count_nonzero(M[i,ids])==1)
    cuts=M[k:]!=0
    return False,tuple(np.flatnonzero(cuts[cuts.sum(axis=1).argmin()]).tolist())

INF=1000
def propagate(lo,hi,s):
    lo,hi=lo.copy(),hi.copy()
    last=None
    while True:
        if (lo>hi).any():
            return None
        mask=bits(lo==0)
        if mask!=last:
            ok,co=rankcut(mask)
            if not ok:
                return None
            if co:
                hi[list(co)]=0
            last=mask
        low=np.where(hi[Z]==INF,-INF,lo[X]+lo[Y]-hi[Z])
        high=np.where((hi[X]==INF)|(hi[Y]==INF),INF,hi[X]+hi[Y]-lo[Z])
        ll,hh=lo.copy(),hi.copy()
        np.maximum.at(ll,J,low)
        np.minimum.at(hh,J,high)
        ll+=(s-ll)%2
        hh=np.where(hh==INF,INF,hh-(hh-s)%2)
        if (ll>hh).any():
            return None
        ll=np.minimum(ll,12+s)
        hh=np.where(hh>12+s,INF,hh)
        if np.array_equal(ll,lo) and np.array_equal(hh,hi):
            return ll,hh
        lo,hi=ll,hh

def rounds(r):
    ids=np.flatnonzero(r)
    v=np.zeros((1<<len(ids),15),dtype=np.int8)
    v[:,ids]=2*((np.arange(len(v),dtype=np.int32)[:,None]>>np.arange(len(ids)))&1)-1
    return v
def quick(root,s,V,Q):
    todo=[root]
    nodes=0
    while todo:
        nodes+=1
        if nodes>80:
            return False
        lo,hi=todo.pop()
        good=(Q<=lo).all(axis=1)
        if good.sum()>=4:
            continue
        can=(Q<=hi).all(axis=1)
        if can.sum()<4:
            return False
        miss=np.maximum(Q[can]-lo,0)
        miss=miss[miss.any(axis=1)]
        m=miss[((miss>0).sum(axis=1)*100+miss.sum(axis=1)).argmin()]
        j=int(np.flatnonzero(m)[0])
        u=int(lo[j])+2*((int(m[j])+1)//2)
        assert lo[j]<u<=hi[j]
        l1,h1=lo.copy(),hi.copy()
        l1[j],h1[j]=u,u-2
        for lb,ub in [(l1,hi),(lo,h1)]:
            q=propagate(lb,ub,s)
            if q is not None:
                todo.append(q)
    return True

loc={sites[i]:j for j,i in enumerate(inside)}
sym=[]
for pm in permutations(range(3)):
    f=[]
    for i in inside:
        a,b=sites[i]
        t=(a,b,7-a-b)
        f.append(loc[t[pm[0]],t[pm[1]]])
    sym.append(f)
todo=set(range(1,1<<15))
cases=[]
while todo:
    m=min(todo)
    orbit={sum(1<<j for i,j in enumerate(f) if m>>i&1) for f in sym}
    todo.difference_update(orbit)
    cases.append((m,len(orbit)))
cases.sort(key=lambda t:(t[0].bit_count(),t[0]))
hard=[]
stats=Counter()
for m,n in cases:
    r=np.array([m>>i&1 for i in range(15)],dtype=np.int16)
    s=(A@r)%2
    root=propagate(s,np.full(63,INF,dtype=np.int64),s)
    if root is None:
        stats['impossible_parities']+=n
        continue
    v=rounds(r)
    Q=np.maximum(-(v@A.T),0).astype(np.int16)
    if quick(root,s,v,Q):
        stats['quick_four_or_impossible']+=n
    else:
        hard.append((m,n,r,s,root))
print('Initial exact pass:',dict(stats),'SAT targets',len(hard),'orbits /',
      sum(n for _,n,*_ in hard),'parities; seconds',round(time.monotonic()-start,1),flush=True)

# Search the truncated SLACK semigroup, not a bounded set of boundaries.
# u=(2s-parity)/2. The largest threshold means "at least", with NO upper
# bound. Thus an UNSAT certificate excludes all sizes of partitions at once.
K=3
def var(j,k):
    assert 1<=k<=K
    return int(j)*K+int(k)
@lru_cache(None)
def sum_template(shift):
    ret=[]
    for a in range(K+1):
        for b in range(K+1):
            for c in range(K):
                d=a+b+shift-c
                if d>=1:
                    ret.append((a,b,c+1,min(K,d)))
    return ret
def dualvec(x):
    v=[Fraction(float(z)).limit_denominator(10000) for z in x]
    q=lcm(*(z.denominator for z in v))
    assert q<10**8
    return np.array([int(z*q) for z in v],dtype=np.int64),q

def integer_offsets(r,lo,known,rad=2,limit=500):
    # Enumerate original hive displacements v=2k+r in a small box. Each
    # row has coefficients in {-1,0,1}; interval propagation is exact as
    # pruning, but a node cap can only leave the test inconclusive.
    pos=(A>0).astype(np.int64)
    neg=(A<0).astype(np.int64)
    f=-((lo+A@r)//2)
    L=np.full(15,-rad,dtype=np.int64)
    U=np.full(15,rad,dtype=np.int64)
    stack=[(L,U)]
    found=[]
    nodes=0
    while stack and len(found)+len(known)<4 and nodes<limit:
        L,U=stack.pop()
        nodes+=1
        while True:
            delta=pos@U-neg@L-f
            if delta.min()<0:
                break
            w=np.where(pos,U[None,:]-delta[:,None],-1000).max(axis=0)
            b=np.where(neg,L[None,:]+delta[:,None],1000).min(axis=0)
            ll=np.maximum(L,w)
            uu=np.minimum(U,b)
            if (ll>uu).any():
                break
            if np.array_equal(ll,L) and np.array_equal(uu,U):
                ids=np.flatnonzero(U>L)
                if not len(ids):
                    v=2*L+r
                    key=tuple(v.tolist())
                    assert (lo+A@v>=0).all()
                    if key not in known:
                        found.append(key)
                else:
                    j=ids[(U-L)[ids].argmin()]
                    t=int((U[j]+L[j])//2)
                    l1,u1=L.copy(),U.copy()
                    l1[j],u1[j]=t+1,t
                    stack.extend([(l1,U),(L,u1)])
                break
            L,U=ll,uu
    return found

def solve_orbit(r,s,root,deadline,st):
    low,high=root
    cl=[]
    for j in range(63):
        for k in range(1,K+1):
            if k>1:
                cl.append([-var(j,k),var(j,k-1)])
            if s[j]+2*k<=low[j]:
                cl.append([var(j,k)])
            if s[j]+2*k>high[j]:
                cl.append([-var(j,k)])
    for a,b,c,d in eqs:
        shift=int((s[a]+s[b]-s[c]-s[d])//2)
        assert (s[a]+s[b]-s[c]-s[d])%2==0
        for i,j,h,k in sum_template(shift):
            z=[var(c,h),var(d,k)]
            if i:
                z.append(-var(a,i))
            if j:
                z.append(-var(b,j))
            cl.append(z)
    V=rounds(r)
    req=np.maximum(-(V@A.T),0)
    ok=(req<=high).all(axis=1)
    V,req=V[ok],req[ok]
    q=np.maximum((req-s+1)//2,0)
    # A true move indicator is forced as soon as its threshold conditions
    # are met. Different numerator displacements count separately.
    top=63*K
    mv=[]
    for row in q:
        if row.max()>K:
            continue
        top+=1
        ids=np.flatnonzero((s+2*row>low)&(row>0))
        cl.append([top]+[-var(i,int(row[i])) for i in ids])
        mv.append(top)
    if len(mv)>3:
        enc=CardEnc.atmost(lits=mv,bound=3,top_id=top,encoding=EncType.seqcounter)
        cl.extend(enc.clauses)
    with Solver(name='g3',bootstrap_with=cl) as sat:
        for iteration in range(500):
            if time.monotonic()>deadline:
                return 'budget'
            if not sat.solve():
                return 'unsat'
            model=sat.get_model()
            k=(np.array(model[:63*K]).reshape(63,K)>0).sum(axis=1)
            lo=np.maximum(low,s+2*k)
            hi=np.minimum(high,np.where(k==K,INF,s+2*k))
            assert (lo<=hi).all()
            ok,cut=rankcut(bits(lo==0))
            if not ok:
                sat.add_clause([-var(j,1) for j in cut if s[j]==0])
                st['rank_cuts']+=1
                continue
            # Find four integer hives at these lower bounds, or an exact
            # dual separating the interval box from the hive-slack space.
            got=np.flatnonzero((req<=lo).all(axis=1))
            assert len(got)<=3
            known={tuple(map(int,V[i])) for i in got}
            new=integer_offsets(r,lo,known)
            if len(known)+len(new)>=4:
                W=np.array(sorted(known)+new,dtype=np.int64)
                assert len(W)==len({tuple(v) for v in W}) and (lo+W@A.T>=0).all()
                thresholds=np.maximum((-((W@A.T).min(axis=0))-s+1)//2,0)
                ids=np.flatnonzero(s+2*thresholds>low)
                assert (thresholds[ids]<=K).all()
                sat.add_clause([-var(i,int(thresholds[i])) for i in ids])
                st['extra_four_cuts']+=1
                continue
            I=np.flatnonzero(hi<INF)
            E=np.vstack((Af,-Af[I]))
            f=np.r_[lo,-hi[I]]
            sol=linprog(np.r_[np.zeros(Af.shape[1]),1],
                        A_ub=-np.column_stack((E,np.ones(len(E)))),b_ub=-f,
                        bounds=[(None,None)]*Af.shape[1]+[(0,None)])
            assert sol.success
            if sol.fun>1e-8:
                y,_=dualvec(-sol.ineqlin.marginals)
                assert y.min()>=0 and not (y@E).any() and y@f>0
                clause=[-var(j,k[j]) for j in np.flatnonzero(y[:63]) if lo[j]>low[j]]
                clause.extend(var(j,k[j]+1) for j in I[y[63:]!=0] if hi[j]<high[j])
                sat.add_clause(clause)
                st['exact_dual_cuts']+=1
                continue
            # Tighten the model box with exact row minima, rounded in the
            # proper parity. A contradiction or four lifted offsets blocks
            # this complete threshold assignment, even if some axes have
            # unbounded slack.
            ll=lo.copy()
            for j in np.flatnonzero(hi>lo):
                sol=linprog(Af[j],A_ub=-E,b_ub=-f,bounds=(None,None))
                assert sol.success
                y,q0=dualvec(-sol.ineqlin.marginals)
                assert y.min()>=0 and np.array_equal(y@E,q0*Af[j])
                val=int(y@f)-q0*int(s[j])
                ll[j]=max(ll[j],int(s[j])+2*(-((-val)//(2*q0))))
            known={tuple(map(int,V[i])) for i in np.flatnonzero((req<=ll).all(axis=1))[:4]}
            if not (ll>hi).any() and len(known)+len(integer_offsets(r,ll,known,3,3000))<4:
                return 'open_box'
            clause=[]
            for j in range(63):
                if lo[j]>low[j]:
                    clause.append(-var(j,k[j]))
                if hi[j]<high[j]:
                    clause.append(var(j,k[j]+1))
            sat.add_clause(clause)
            st['rounded_box_cuts']+=1
    return 'budget'

st=Counter()
opened=[]
for i,(m,n,r,s,root) in enumerate(hard):
    if time.monotonic()-start>275:
        break
    result=solve_orbit(r,s,root,min(start+277,time.monotonic()+2),st)
    stats['SAT_'+result]+=n
    if result!='unsat':
        opened.append((m,n,result))
    if (i+1)%100==0:
        print('SAT orbits',i+1,'of',len(hard),dict(stats),'seconds',
              round(time.monotonic()-start,1),flush=True)
print('Rank-seven half-integral vertex sieve, all boundary sizes: weighted parity counts',
      dict(stats),'learned certificate counts',dict(st),'opened masks',opened[:35],
      'processed',sum(stats.values()),'of 32767; seconds',round(time.monotonic()-start,1),flush=True)
```

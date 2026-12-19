```python
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from math import lcm
import time
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer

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
edge=np.array([[ix[k,0] for k in range(8)],[ix[7-k,k] for k in range(8)],
               [ix[0,k] for k in range(8)]])
parts=np.diff(np.eye(36,dtype=np.int64)[edge],axis=1)
pairs={tuple(Af[i]+Af[j]):(i,j) for i,j in combinations(range(63),2)}
gap=[[pairs[tuple(a-b)] for a,b in zip(side,side[1:])] for side in parts]

def lr(a,b,c,cap=2):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    lookup={v:t for t,v in enumerate(cells)}
    top=[lookup.get((i-1,j),-1) for i,j in cells]
    right=[lookup.get((i,j+1),-1) for i,j in cells]
    word=[0]*len(cells)
    used=[0]*len(b)
    def rec(t,left):
        if t==len(cells):
            return 1
        lo=word[top[t]]+1 if top[t]>=0 else 0
        hi=min(cells[t][0],word[right[t]] if right[t]>=0 else len(b)-1)
        ct=0
        for k in range(lo,hi+1):
            if used[k]==b[k] or (k and used[k]==used[k-1]):
                continue
            used[k]+=1
            word[t]=k
            ct+=rec(t+1,left-ct)
            used[k]-=1
            if ct==left:
                break
        return ct
    return rec(0,cap)

def rat(x):
    v=[Fraction(float(z)).limit_denominator(10000) for z in x]
    q=lcm(*(z.denominator for z in v))
    assert q<10**8
    return np.array([int(z*q) for z in v],dtype=np.int64),q

K=4
def var(j,k):
    assert 1<=k<=K
    return int(j)*K+int(k)
cl=[]
for j in range(63):
    for k in range(2,K+1):
        cl.append([-var(j,k),var(j,k-1)])

# A strictly positive Horn form must use at least one positive rhombus
# in any nonnegative dual decomposition of the form. This allows one
# semigroup sieve to cover many repeated-part faces simultaneously.
horns=0
for r in range(1,7):
    S=list(combinations(range(7),r))
    p={I:tuple(reversed([u-i for i,u in enumerate(I)])) for I in S}
    fs=[{I:side[list(I)].sum(axis=0) for I in S} for side in parts]
    for I,J,T in product(S,repeat=3):
        if sum(p[I])+sum(p[J])!=sum(p[T]) or lr(p[I],p[J],p[T])!=1:
            continue
        v=fs[0][I]+fs[1][J]-fs[2][T]
        sol=linprog(np.ones(63),A_eq=Af.T,b_eq=v)
        assert sol.success
        y,q=rat(sol.x)
        assert y.min()>=0 and np.array_equal(y@Af,q*v)
        cl.append([var(i,1) for i in np.flatnonzero(y)])
        horns+=1
assert horns==2042

for p in inside:
    I=np.flatnonzero((rh[:,:2]==p).any(axis=1))
    other=np.where(rh[I,0]==p,rh[I,1],rh[I,0])
    dx=np.array([sites[j] for j in other])-sites[p]
    for v in (dx[:,0],dx[:,1],dx.sum(axis=1)):
        S,T=I[v>0],I[v<0]
        assert np.array_equal(Af[S].sum(axis=0),Af[T].sum(axis=0))
        for (a,b),(c,d) in [(S,T),(T,S)]:
            for i,j in product(range(K+1),repeat=2):
                for h in range(min(i+j,K)):
                    row=[var(c,h+1),var(d,min(K,i+j-h))]
                    if i:
                        row.append(-var(a,i))
                    if j:
                        row.append(-var(b,j))
                    cl.append(row)
top=63*K
intervals=[]
for side in gap:
    for l in range(6):
        group=set()
        for u in range(l,6):
            group.update(side[u])
            top+=1
            intervals.append(top)
            cl.append([top]+[var(i,1) for i in group])
# For a block of m equal adjacent parts, exactly binom(m,2) intervals
# of gaps vanish. Hence an upper bound on this unary sum is precisely
# the requested lower bound on 15 - sum binom(block size,2).
tot=ITotalizer(lits=intervals,ubound=13,top_id=top)
top=tot.top_id
cl.extend(tot.cnf.clauses)

# Choose the lexicographically least integer hive in its fiber as anchor.
# A feasible negative move contradicts this choice. Three distinct positive
# moves certify four hives, uniformly throughout this slack upper ideal.
V=(np.arange(1,32768,dtype=np.int32)[:,None]>>np.arange(15))&1
blocks=[V,-V]
for s in (2,3,4):
    Z=np.zeros((len(list(combinations(range(15),s)))*(2**s-2),15),dtype=np.int8)
    off=0
    signs=np.array(list(product((-1,1),repeat=s)),dtype=np.int8)[1:-1]
    for I in combinations(range(15),s):
        Z[off:off+len(signs),list(I)]=signs
        off+=len(signs)
    blocks.append(Z)
V=np.vstack(blocks).astype(np.int8)
req=np.maximum(-(V@A.T),0).astype(np.int8)
assert req.max()<=K
def mask(row):
    return sum(1<<(var(i,int(row[i]))-1) for i in np.flatnonzero(row))
def lits(m):
    a=[]
    while m:
        u=m&-m
        a.append(u.bit_length())
        m^=u
    return a
def all_mask(row):
    return sum(((1<<int(row[i]))-1)<<(K*int(i)) for i in np.flatnonzero(row))

neg=V[np.arange(len(V)),(V!=0).argmax(axis=1)]<0
# Keep all individually minimal negative requirements. On the positive
# side only a small initial list is needed; omitted moves are added lazily.
small=[]
for i in np.argsort(req.sum(axis=1),kind='stable'):
    if not neg[i]:
        continue
    r=req[i]
    if np.count_nonzero(r)>10:
        continue
    m=all_mask(r)
    if any(v&~m==0 for v in small):
        continue
    a=mask(r)
    small.append(a)
    cl.append([-j for j in lits(a)])
mv=[]
for i in np.flatnonzero((~neg)&((req!=0).sum(axis=1)<=5)):
    r=req[i]
    m=all_mask(r)
    if any(v&~m==0 for v in small):
        continue
    top+=1
    mv.append(top)
    cl.append([top]+[-j for j in lits(mask(r))])
enc=CardEnc.atmost(lits=mv,bound=2,top_id=top,encoding=EncType.seqcounter)
cl.extend(enc.clauses)
print('Strict Horn forms',horns,'minimal negative certificates',len(small),
      'initial positive moves',len(mv),'clauses',len(cl),'setup seconds',
      round(time.monotonic()-start,1),flush=True)

def more_moves(lo,limit=1600,rad=2):
    L=np.full(15,-rad,dtype=int)
    U=-L
    stack=[(L,U)]
    got=[]
    for step in range(limit):
        if not stack:
            break
        L,U=stack.pop()
        while True:
            d=Ap@U-An@L+lo
            if d.min()<0:
                break
            ll=np.maximum(L,np.where(Ap,U[None,:]-d[:,None],-1000).max(axis=0))
            uu=np.minimum(U,np.where(An,L[None,:]+d[:,None],1000).min(axis=0))
            if (ll>uu).any():
                break
            if np.array_equal(ll,L) and np.array_equal(uu,U):
                ids=np.flatnonzero(U>L)
                if len(ids):
                    j=ids[0]
                    k=int((U[j]+L[j])//2)
                    l1,u1=L.copy(),U.copy()
                    l1[j],u1[j]=k+1,k
                    stack.extend([(l1,U),(L,u1)])
                elif L.any():
                    assert (lo+A@L>=0).all()
                    if L[np.flatnonzero(L)[0]]<0:
                        return [L]
                    got.append(L)
                    if len(got)==3:
                        return got
                break
            L,U=ll,uu
    return []

st=Counter()
last=None
with Solver(name='g4',bootstrap_with=cl) as sat:
    sat.conf_budget(30000)
    for d in range(15,2,-1):
        stage=time.monotonic()
        result='unfinished'
        while time.monotonic()-start<275:
            sat.conf_budget(30000)
            res=sat.solve_limited(assumptions=[-tot.rhs[15-d]])
            if res is False:
                result='all_boundaries_closed'
                break
            if res is None:
                st['conflict_batches']+=1
                continue
            mod=sat.get_model()
            lo=(np.array(mod[:63*K]).reshape(63,K)>0).sum(axis=1)
            hi=np.where(lo==K,10000,lo)
            got=np.flatnonzero((req<=lo).all(axis=1))
            nn=got[neg[got]]
            if len(nn):
                for j in nn[:20]:
                    sat.add_clause([-i for i in lits(mask(req[j]))])
                st['negative_cut_models']+=1
                continue
            if len(got)>=3:
                base=got[np.argsort(req[got].sum(axis=1))[:12]]
                for i in range(0,len(base)-2):
                    v=np.max(req[base[i:i+3]],axis=0)
                    sat.add_clause([-j for j in lits(mask(v))])
                st['four_cut_models']+=1
                continue
            ext=more_moves(lo)
            if ext:
                v=np.maximum(-(np.array(ext)@A.T).min(axis=0),0)
                assert (v<=lo).all()
                sat.add_clause([-j for j in lits(mask(v))])
                st['extra_moves']+=1
                continue
            I=np.flatnonzero(hi<10000)
            E,f=np.vstack((Af,-Af[I])),np.r_[lo,-hi[I]]
            sol=linprog(np.r_[np.zeros(36),1],
                        A_ub=-np.column_stack((E,np.ones(len(E)))),b_ub=-f,
                        bounds=[(None,None)]*36+[(0,None)])
            assert sol.success
            if sol.fun>1e-8:
                y,_=rat(-sol.ineqlin.marginals)
                assert y.min()>=0 and not (y@E).any() and y@f>0
                clause=[-var(j,lo[j]) for j in np.flatnonzero(y[:63]) if lo[j]]
                clause.extend(var(j,hi[j]+1) for j in I[y[63:]!=0])
                sat.add_clause(clause)
                st['dual_infeasibility']+=1
                continue
            ll=lo.copy()
            for j in np.flatnonzero(lo==K):
                sol=linprog(Af[j],A_ub=-E,b_ub=-f,bounds=(None,None))
                assert sol.success
                y,q=rat(-sol.ineqlin.marginals)
                assert y.min()>=0 and np.array_equal(y@E,q*Af[j])
                ll[j]=max(ll[j],-((-int(y@f))//q))
            ext=more_moves(ll,7000,3)
            if ext:
                sat.add_clause([-var(j,lo[j]) for j in range(63) if lo[j]]+
                               [var(j,hi[j]+1) for j in I])
                st['integer_slack_rounding']+=1
                continue
            result='unresolved_slack_box'
            last=(lo.tolist(),ll.tolist(),len(got))
            break
        print('target dimension >=',d,result,'stage_seconds',round(time.monotonic()-stage,1),
              'cumulative cuts',dict(st),'elapsed',round(time.monotonic()-start,1),flush=True)
        if result!='all_boundaries_closed':
            break
print('First unresolved box (not a counterexample)',last,flush=True)
```

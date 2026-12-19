```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from fractions import Fraction
from math import lcm, comb
import time
import numpy as np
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
parts=np.diff(np.eye(36,dtype=np.int64)[edge],axis=1)
pairs={tuple(Af[i]+Af[j]):(i,j) for i,j in combinations(range(63),2)}
gap=[pairs[tuple(a-b)] for side in parts for a,b in zip(side,side[1:])]
gap=gap[:12]+gap[12:][::-1]

def lr(a,b,c,cap=2):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    idx={v:j for j,v in enumerate(cells)}
    top=[idx.get((i-1,j),-1) for i,j in cells]
    right=[idx.get((i,j+1),-1) for i,j in cells]
    used=[0]*len(b)
    word=[0]*len(cells)
    def rec(t,left):
        if t==len(cells): return 1
        lo=word[top[t]]+1 if top[t]>=0 else 0
        hi=min(cells[t][0],word[right[t]] if right[t]>=0 else len(b)-1)
        n=0
        for k in range(lo,hi+1):
            if used[k]==b[k] or (k and used[k]>=used[k-1]): continue
            used[k]+=1
            word[t]=k
            n+=rec(t+1,left-n)
            used[k]-=1
            if n==left: break
        return n
    return rec(0,cap)
def rat(x):
    v=[Fraction(float(z)).limit_denominator(10000) for z in x]
    q=lcm(*(z.denominator for z in v))
    assert q<10**8
    return np.array([int(z*q) for z in v],dtype=np.int64),q

K=4
def var(j,k):
    assert 1<=k<=K
    return K*int(j)+int(k)
cl=[]
for j in range(63):
    for k in range(2,K+1): cl.append([-var(j,k),var(j,k-1)])
def gv(i): return 63*K+int(i)+1
for i,(a,b) in enumerate(gap):
    g=gv(i)
    cl.extend([[-g,var(a,1),var(b,1)],[-var(a,1),g],[-var(b,1),g]])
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
                    if i: row.append(-var(a,i))
                    if j: row.append(-var(b,j))
                    cl.append(row)
horns=0
for d in range(1,7):
    S=list(combinations(range(7),d))
    p={I:tuple(reversed([u-i for i,u in enumerate(I)])) for I in S}
    fs=[{I:side[list(I)].sum(axis=0) for I in S} for side in parts]
    for I,J,T in product(S,repeat=3):
        if sum(p[I])+sum(p[J])!=sum(p[T]) or lr(p[I],p[J],p[T])!=1: continue
        v=fs[0][I]+fs[1][J]-fs[2][T]
        sol=linprog(np.ones(63),A_eq=Af.T,b_eq=v)
        assert sol.success
        y,q=rat(sol.x)
        assert y.min()>=0 and np.array_equal(y@Af,q*v)
        cl.append([var(i,1) for i in np.flatnonzero(y)])
        horns+=1
assert horns==2042

# Compile the monotone four-hive certificates, rather than learning them
# one model at a time. A dominated positive move may only be dropped
# after THREE distinct easier positive moves (or one negative move).
V=((np.arange(1,32768,dtype=int)[:,None]>>np.arange(15))&1).astype(np.int8)
blocks=[V,-V]
for s in (2,3,4,5):
    signs=np.array(list(product((-1,1),repeat=s)),dtype=np.int8)[1:-1]
    inds=list(combinations(range(15),s))
    Z=np.zeros((len(inds),len(signs),15),dtype=np.int8)
    for i,I in enumerate(inds):
        Z[i][:,list(I)]=signs
    blocks.append(Z.reshape(-1,15))
V=np.vstack(blocks)
assert len(V)==len(np.unique(V,axis=0))
Q=np.maximum(-(V@A.astype(np.int8).T),0)
assert Q.max()<=K
neg=V[np.arange(len(V)),(V!=0).argmax(axis=1)]<0
def conditions(row):
    return [var(j,int(row[j])) for j in np.flatnonzero(row)]

class Rules:
    def __init__(self):
        self.by=[[0]*(K+1) for _ in range(63)]
        self.all=0
    def dominated(self,row):
        v=self.all
        for a,k in zip(self.by,row):
            v &= ~a[k]
            if not v: break
        return v
    def add(self,row):
        u=self.all+1
        self.all|=u
        for j in np.flatnonzero(row):
            a=self.by[j]
            for k in range(row[j]): a[k]|=u

bad,good=Rules(),Rules()
order=np.argsort(Q.sum(axis=1),kind='stable')
for i in order[neg[order]]:
    r=Q[i]
    if np.count_nonzero(r)>12 or bad.dominated(r): continue
    bad.add(r)
    cl.append([-u for u in conditions(r)])
mv=[]
top=gv(17)
for i in order[~neg[order]]:
    r=Q[i]
    if np.count_nonzero(r)>11 or bad.dominated(r) or good.dominated(r).bit_count()>=3: continue
    good.add(r)
    top+=1
    mv.append(top)
    u=conditions(r)
    cl.append([top]+[-j for j in u])
    cl.extend([[-top,j] for j in u])
cl.extend(CardEnc.atmost(lits=mv,bound=2,top_id=top,encoding=EncType.seqcounter).clauses)
print('Initial exact certificate library: negative',bad.all.bit_count(),'positive',len(mv),
      'Horn forms',horns,'clauses',len(cl),'seconds',round(time.monotonic()-start,1),flush=True)

def extra(lo):
    todo=[(np.full(15,-3,dtype=int),np.full(15,3,dtype=int))]
    ws=[]
    for _ in range(1000):
        if not todo: break
        L,U=todo.pop()
        while True:
            d=Ap@U-An@L+lo
            if d.min()<0: break
            ll=np.maximum(L,np.where(Ap,U[None,:]-d[:,None],-1000).max(axis=0))
            uu=np.minimum(U,np.where(An,L[None,:]+d[:,None],1000).min(axis=0))
            if (ll>uu).any(): break
            if np.array_equal(ll,L) and np.array_equal(uu,U):
                ids=np.flatnonzero(U>L)
                if len(ids):
                    j=ids[0]
                    k=int((U[j]+L[j])//2)
                    l1,u1=L.copy(),U.copy()
                    l1[j],u1[j]=k+1,k
                    todo.extend([(l1,U),(L,u1)])
                elif L.any():
                    assert (lo+A@L>=0).all()
                    if L[np.flatnonzero(L)[0]]<0: return [L]
                    ws.append(L)
                    if len(ws)==3: return ws
                break
            L,U=ll,uu
    return []

cuts=Counter()
def learn(sat):
    mod=np.array(sat.get_model()[:63*K])
    assert np.array_equal(abs(mod),np.arange(1,63*K+1))
    lo=(mod.reshape(63,K)>0).sum(axis=1)
    ids=np.flatnonzero((Q<=lo).all(axis=1))
    nn=ids[neg[ids]]
    if len(nn):
        for j in nn[:20]: sat.add_clause([-i for i in conditions(Q[j])])
        cuts['negative']+=1
        return True
    if len(ids)>=3:
        ids=ids[np.argsort(Q[ids].sum(axis=1))[:12]]
        for j in range(len(ids)-2):
            r=Q[ids[j:j+3]].max(axis=0)
            sat.add_clause([-i for i in conditions(r)])
        cuts['four']+=1
        return True
    ws=extra(lo)
    if ws:
        r=np.maximum(-(np.array(ws)@A.T).min(axis=0),0)
        assert (r<=lo).all()
        sat.add_clause([-i for i in conditions(r)])
        cuts['other_move']+=1
        return True
    I=np.flatnonzero(lo<K)
    E,f=np.vstack((Af,-Af[I])),np.r_[lo,-lo[I]]
    so=linprog(np.r_[np.zeros(36),1],A_ub=-np.column_stack((E,np.ones(len(E)))),
               b_ub=-f,bounds=[(None,None)]*36+[(0,None)])
    assert so.success
    if so.fun>1e-8:
        y,_=rat(-so.ineqlin.marginals)
        assert y.min()>=0 and not (y@E).any() and y@f>0
        row=[-var(j,lo[j]) for j in np.flatnonzero(y[:63]) if lo[j]]
        row.extend(var(j,lo[j]+1) for j in I[y[63:]!=0])
        sat.add_clause(row)
        cuts['infeasible']+=1
        return True
    return False

def cost(m):
    q=[0]+[k for k in range(1,7) if m>>(k-1)&1]+[7]
    return sum(comb(j-i,2) for i,j in zip(q,q[1:]))
cs=list(map(cost,range(64)))
def dual(m): return int(f'{m:06b}'[::-1],2)
def split(m): return (m&63,(m>>6)&63,m>>12)
def join(p): return p[0]|(p[1]<<6)|(p[2]<<12)
def orbit(p,n):
    for pm in permutations(range(3)):
        for f in (lambda x:x,dual):
            yield join(tuple(f(split(p)[j]) for j in pm)),join(tuple(f(split(n)[j]) for j in pm))

pats={d:[] for d in range(7,14)}
for p in combinations_with_replacement(range(1,64),3):
    d=15-sum(cs[m] for m in p)
    if d in pats and p<=tuple(sorted(map(dual,p))): pats[d].append(join(p))
cores=set()
def ruled(m):
    return any(p&m==p and not(n&m) for p,n in cores)
def record(core):
    p=sum(1<<(j-gv(0)) for j in core if j>0)
    n=sum(1<<(-j-gv(0)) for j in core if j<0)
    cores.update(orbit(p,n))

# An UNSAT assumption core only fixes some of the positive/zero gaps.
# Its translations to the 12 invariant-weight symmetries exclude every
# matching pattern for the actual LR problem, even if their SAT relaxations
# differ. Never treat a conflict-budget exit as an infeasibility proof.
unres=[]
with Solver(name='g4',bootstrap_with=cl) as sat:
    for d in range(13,6,-1):
        for m in pats[d]:
            if time.monotonic()-start>=275: break
            if ruled(m): continue
            pos=[gv(j) for j in range(18) if m>>j&1]
            negs=[-gv(j) for j in range(18) if not(m>>j&1)]
            for exact in (False,True):
                assumptions=pos+(negs if exact else [])
                until=min(start+275,time.monotonic()+(1.6 if exact else .45))
                rr=None
                while time.monotonic()<until:
                    sat.conf_budget(1800)
                    rr=sat.solve_limited(assumptions=assumptions)
                    if rr is False:
                        core=sat.get_core() or []
                        record(core)
                        cuts['UNSAT_cores']+=1
                        break
                    if rr and not learn(sat): break
                if rr is False: break
            if not ruled(m): unres.append((d,split(m)))
        print('after dimension',d,'closed/total in dimensions 7..13',
              {j:(sum(ruled(m) for m in pats[j]),len(pats[j])) for j in pats},
              'certificate counts',dict(cuts),'elapsed',round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>=275: break
print('Still-open tested patterns (not counterexamples)',
      [(d,p) for d,p in unres if not ruled(join(p))][:6],flush=True)
```

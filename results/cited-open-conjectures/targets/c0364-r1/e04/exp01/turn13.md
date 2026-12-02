```python
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
V = [(i,j) for i in range(8) for j in range(8-i)]
ix = {v:k for k,v in enumerate(V)}
inn = [k for k,(i,j) in enumerate(V) if i*j and i+j<7]
adj = [{ix[i+a,j+b] for a,b in ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
        if (i+a,j+b) in ix} for i,j in V]
rows = []
for i in range(36):
    for j in sorted(adj[i]):
        p = adj[i]&adj[j]
        if i<j and len(p)==2:
            r=np.zeros(36,dtype=np.int32); r[[i,j]]=1; r[list(p)]=-1
            rows.append(r)
R=np.array(rows); N=R[:,inn]
assert N.shape==(63,15)
E=[np.diff(np.eye(36,dtype=np.int32)[[ix[z] for z in path]],axis=0)
   for path in ([(i,0) for i in range(8)],[(7-i,i) for i in range(8)],[(0,i) for i in range(8)])]
G=np.vstack([e[:-1]-e[1:] for e in E])
bygap={tuple(r):k for k,r in enumerate(G)}
sym=[]
for p in permutations(range(3)):
    vp=[ix[tuple((i,j,7-i-j)[a] for a in p[:2])] for i,j in V]
    sym.append([bygap[tuple(r[vp])] for r in G])
def canonical(J):
    return min(tuple(sorted(o[i] for i in J)) for o in sym)
def bm(ids): return sum(1<<int(i) for i in ids)
def indices(m):
    while m:
        t=m&-m; yield t.bit_length()-1; m-=t
pairs=defaultdict(list)
for i,j in combinations(range(63),2): pairs[tuple(R[i]+R[j])].append((i,j))
gaprh=[pairs[tuple(r)][0] for r in G]
assert all(len(pairs[tuple(r)])==1 for r in G)
imp=[(bm(a),bm(b)) for group in pairs.values() for a,b in permutations(group,2)]
def closure(J):
    v=0
    for i in J: v|=bm(gaprh[i])
    while True:
        old=v
        for a,b in imp:
            if v&a==a: v|=b
        if v==old: return v
def rank6(m):
    # A nonzero minor modulo 101 is a nonzero minor over Q.
    piv={}
    for i in indices(m):
        r=N[i].copy()%101
        for j in sorted(piv):
            if r[j]: r=(r-r[j]*piv[j])%101
        nz=np.flatnonzero(r)
        if len(nz):
            j=int(nz[0]); piv[j]=r*pow(int(r[j]),-1,101)%101
            if len(piv)==6: break
    return len(piv)
def cost(J):
    s=set(J); run=c=0
    for i in range(18):
        if i%6==0: run=0
        run=run+1 if i in s else 0
        c+=run
    return c

def lr2(a,b,v):
    if sum(a)+sum(b)!=sum(v) or any(x>y for x,y in zip(a,v)): return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    idx={c:k for k,c in enumerate(cells)}
    nb=[(idx.get((i-1,j),-1),idx.get((i,j+1),-1),i) for i,j in cells]
    u,w=[0]*len(b),[0]*len(cells)
    def rec(k):
        if k==len(w): return 1
        t,r,i=nb[k]; out=0
        for j in range(w[t]+1 if t>=0 else 0,1+min(i,w[r] if r>=0 else len(b)-1)):
            if u[j]>=b[j] or (j and u[j]>=u[j-1]): continue
            u[j]+=1; w[k]=j; out+=rec(k+1); u[j]-=1
            if out>=2: return 2
        return out
    return rec(0)
H=[]
for r in range(1,7):
    ss=list(combinations(range(7),r))
    sh={I:tuple(x-j for j,x in reversed(list(enumerate(I)))) for I in ss}
    by=defaultdict(list)
    for K in ss: by[sum(sh[K])].append(K)
    for I,J in product(ss,repeat=2):
        for K in by[sum(sh[I])+sum(sh[J])]:
            if lr2(sh[I],sh[J],sh[K])==1:
                H.append(E[0][list(I)].sum(axis=0)+E[1][list(J)].sum(axis=0)-E[2][list(K)].sum(axis=0))
assert len(H)==2042
hcuts=[]
for h in H:
    res=linprog(np.ones(63),A_eq=R.T,b_eq=h,bounds=(0,None),method="highs")
    assert res.success
    ids=np.flatnonzero(res.x>1e-8)
    q=[Fraction(float(x)).limit_denominator(10000) for x in res.x[ids]]
    d=lcm(*(x.denominator for x in q))
    m=np.array([x.numerator*(d//x.denominator) for x in q],dtype=object)
    assert min(m)>0 and np.all(m@R[ids]==d*h)
    hcuts.append(bm(ids))

# Independently audit the dimension cutoff: every support of cost >5
# contains a minimal one. Six zero gaps suffice to reach cost six.
# For each minimal support, force rhombi to zero by exact equal-sum
# identities, then either find six independent fixed interior normals
# or identify a tight factorizing Horn inequality.
gate=Counter(); miss=[]
for r in range(1,7):
    for J in combinations(range(18),r):
        if cost(J)<6 or any(cost(J[:i]+J[i+1:])>=6 for i in range(r)): continue
        if canonical(J)!=J: continue
        z=closure(J)
        if rank6(z)==6: gate[r,"d<=9"]+=1
        elif any(z&m==m for m in hcuts): gate[r,"Horn-tight"]+=1
        else: miss.append((J,list(indices(z))))
print("Minimal supports crossing cost 5, modulo six triangle symmetries:",
      dict(sorted(gate.items())),"unaudited",len(miss),"first",miss[:2],flush=True)

# Complete costs 0,1,2 directly with the same four-hive test as costs
# 3,4,5. This avoids inferring small support cost from a dimension formula.
S=Solver(name="g4")
def add(c): S.add_clause(list(map(int,c)))
def g(j,t): return 3*int(j)+int(t)
top=189
def new():
    global top
    top+=1
    return top
for j in range(63):
    for k in (1,2): add([-g(j,k+1),g(j,k)])
for m in hcuts: add([g(j,1) for j in indices(m)])
zs=[]
for i,j in gaprh:
    z=new(); zs.append(z)
    add([-z,-g(i,1)]); add([-z,-g(j,1)]); add([z,g(i,1),g(j,1)])
for group in pairs.values():
    for A,B in permutations(group,2):
        for t,u in product(range(4),repeat=2):
            ant=([-g(A[0],t)] if t else [])+([-g(A[1],u)] if u else [])
            for k in range(1,4):
                l=t+u-k+1
                if 1<=l<=3: add(ant+[g(B[0],k),g(B[1],l)])
U=((np.arange(1,1<<15)[:,None]>>np.arange(15))&1).astype(np.int16)
more=[]
for r in (2,3):
    for js in combinations(range(15),r):
        for ss in product((-1,1),repeat=r):
            if min(ss)==max(ss) or (sum(ss),ss[0])<=(0,0): continue
            u=np.zeros(15,dtype=np.int16); u[list(js)]=ss; more.append(u)
for j in range(15):
    for t in (2,3):
        u=np.zeros(15,dtype=np.int16); u[j]=t; more.append(u)
U=np.vstack([U,more])
assert len(set(map(tuple,U)))==len(U)
T=U@N.astype(np.int16).T
assert np.max(np.abs(T))<=3
def prune(A,k):
    A=A[np.argsort(A.sum(axis=1),kind="stable")]
    allbits=(1<<len(A))-1; tabs=[]; pack=[]
    for t in range(1,int(A.max())+1):
        p=np.packbits(A>=t,axis=1,bitorder="little"); pack.append(p)
        for col in p.T:
            blocked=[int.from_bytes(np.packbits((col&(1<<i))!=0,bitorder="little").tobytes(),"little")
                     for i in range(8)]
            tab=[allbits]*256
            for v in range(254,-1,-1):
                bit=(255-v)&-(255-v)
                tab[v]=tab[v|bit]&~blocked[bit.bit_length()-1]
            tabs.append(tab)
    out=[]
    for i,row in enumerate(np.hstack(pack)):
        e=(1<<i)-1
        for tab,x in zip(tabs,row):
            e &= tab[x]
            if not e: break
        if e.bit_count()<k: out.append(i)
    return A[out]
def req(v): return [g(j,v[j]) for j in np.flatnonzero(v)]
for v in prune(np.maximum(-T,0),1): add([-w for w in req(v)])
neg=[]
for v in prune(np.maximum(T,0),3):
    z=new(); neg.append(z); add([z]+[-w for w in req(v)])
enc=CardEnc.atmost(neg,2,top_id=top,encoding=EncType.seqcounter)
S.append_formula(enc.clauses)
res=Counter(); openm=[]
for r in range(3):
    for J in combinations(range(18),r):
        c=cost(J)
        if c>2 or canonical(J)!=J: continue
        ass=[z if i in J else -z for i,z in enumerate(zs)]
        S.conf_budget(180000)
        ok=S.solve_limited(assumptions=ass)
        if ok is False: res[c,"UNSAT"]+=1
        else: openm.append((J,"budget" if ok is None else "SAT abstraction"))
print("Four-hive test, all Horn-strict supports of cost <=2, no size cutoff:",
      dict(sorted(res.items())),"unresolved",openm)
print("Combined with exact-cost 3,4,5 orbit counts (103,301,629),",
      "completed support orbits",sum(res.values())+103+301+629,
      "elapsed",round(monotonic()-start,1),flush=True)
```

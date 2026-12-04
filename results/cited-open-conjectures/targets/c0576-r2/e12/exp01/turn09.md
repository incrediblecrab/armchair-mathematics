```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb,lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,hstack,csr_matrix
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType

E=255
def sub(x,y): return x&y==x
def rf(s):
    v={0}
    for i in range(1,8):
        if s>>(i-1)&1:v|={u^i for u in v}
    return min(3,len(v).bit_length()-1+bool(s&128))
rk=[s.bit_count()+rf(E^s)-3 for s in range(256)]
fl=[s for s in range(256) if all(rk[s|1<<i]>rk[s] for i in range(8) if not s>>i&1)]
P,L,R,H=[[s for s in fl if rk[s]==i] for i in range(1,5)]
ids={f:i for i,f in enumerate(fl)}; hid={h:i+1 for i,h in enumerate(H)}
hs={f:[h for h in H if sub(f,h)] for f in P+L+R}
perms=[]
for x,y,z in permutations(range(1,8),3):
    if x^y==z:continue
    img=[(x if i&1 else 0)^(y if i&2 else 0)^(z if i&4 else 0) for i in range(1,8)]+[8]
    perms.append([sum(1<<(j-1) for i,j in enumerate(img) if f>>i&1) for f in range(256)])
I={(p,b):[g for g in fl if p!=g!=b and sub(p,g) and sub(g,b)] for p,b in combinations(fl,2) if sub(p,b)}
n=len(fl); rows=[]; rhs=[]
def row(terms,b=0):
    d=Counter()
    for i,v in terms:d[i]+=v
    rows.append(d);rhs.append(b)
def new():
    global n
    n+=1
    return n-1
root=new(); inc=defaultdict(list);inc[0,E].append(root)
for (p,b),gs in sorted(I.items(),key=lambda t:rk[t[0][0]]-rk[t[0][1]]):
    incoming=[(j,1) for j in inc[p,b]]
    if not gs:row([(ids[p],1),(ids[b],-1)])
    elif rk[b]-rk[p]==2:
        row(incoming+[(ids[g],1) for g in gs]+[(ids[p],1-len(gs)),(ids[b],-1)])
    else:
        atoms=[g for g in gs if rk[g]==rk[p]+1]
        js=[new() for a in atoms]
        eq=[(j,1) for j in js]+[(ids[p],1),(ids[b],-1)]
        row(eq);row([(j,-v) for j,v in eq])
        flows=[]
        for g in gs:
            f=new();flows.append(f)
            row([(f,1),(ids[g],1),(ids[p],-1)]+[(j,-1) for a,j in zip(atoms,js) if sub(a,g)])
            if rk[g]-rk[p]>=2:inc[p,g].append(f)
            if rk[b]-rk[g]>=2:inc[g,b].append(f)
        row(incoming+[(f,-1) for f in flows])
for h in H:row([(ids[h],1)],7)
for l,r in product(L,R):
    if rk[l|r]==5:row([(ids[l],1),(ids[r],1)],7)
for T in combinations(L,3):
    if all(not(x&y) for x,y in combinations(T,2)):row([(ids[x],1) for x in T],7)
ii=[];jj=[];vv=[]
for i,d in enumerate(rows):
    for j,w in d.items():
        if w:ii.append(i);jj.append(j);vv.append(w)
A=coo_matrix((vv,(ii,jj)),shape=(len(rows),n),dtype=np.int64).tocsr()
b0=np.array(rhs,dtype=np.int64)
# A single elastic variable makes the LP always feasible. Any
# nonnegative row multipliers can certify infeasibility or zero flow
# for the original unrelaxed problem, independently of optimality.
Ae=hstack([A,csr_matrix(-np.ones((len(rows),1)))],format='csr')
obj=np.zeros(n,dtype=np.int64);obj[root]=-1
B=lambda t:t*(t-1)//2
def qval(l,c,Y,b):
    e=35-sum(b[h]==4 for h in H)
    for r,y in Y.items():
        for k in range(3,y+1):e+=comb(k-1,2)*(k-7+sum(b[h]-k for h in hs[r]))
    for k in range(2,c+1):
        above=[r for r in Y if sub(l,r)]
        n0=k-8+sum(Y[r]-k for r in above)
        e-=(k-1)*(B(n0+2)-sum(B(b[h]-k-sum(Y[r]-k for r in above if sub(r,h))) for h in hs[l]))
    return e
common=[]
for p in P:
    h4=[h for h in hs[p] if h.bit_count()==4]
    for k in (3,5,7):
        for T in combinations(h4,k):
            if all(2*sum(bool(h&q) for h in T)<k for q in P if q!=p):
                common.append([-hid[h] for h in T])
disj={u:[T for T in combinations(hs[u],3) if all(x&y==u for x,y in combinations(T,2))] for u in L}
def cert(res,lo,hi):
    if max(-res.ineqlin.marginals)>10**6:return None
    rr=[Fraction(float(-t)).limit_denominator(10000) if t<0 else Fraction(0) for t in res.ineqlin.marginals]
    d=lcm(*(x.denominator for x in rr))
    if d>10**7:return None
    lam=np.array([int(x*d) for x in rr],dtype=np.int64)
    assert min(lam)>=0
    v=d*obj+A.T@lam
    val=int(np.minimum(v*lo,v*hi).sum()-b0@lam)
    return val,v,d
start=monotonic()
for c,l in product((4,3),(3,129)):
    through=[r for r in R if sub(l,r)]
    outside=[r for r in R if rk[l|r]==5]
    stab=[g for g in perms if g[l]==l]
    seeds=set()
    for k in range(3):
        for T in combinations(outside,k):
            if any(rk[r|s]!=5 for r,s in combinations(T,2)):continue
            if k==2 and any(all(rk[r|s]==5 for s in T) for r in through):continue
            for yy in product(range(3,min(4,7-c)+1),repeat=k):
                for up in ([0]+through if c==3 else [0]):
                    seeds.add(tuple(sorted([(r,c+int(r==up)) for r in through]+list(zip(T,yy)))))
    cnt=Counter(); checks=Counter();first=None
    while seeds and monotonic()-start<275:
        S=min(seeds); O={tuple(sorted((g[r],y) for r,y in S)) for g in stab}
        assert O<=seeds
        seeds-=O; Y=dict(S)
        group=[g for g in stab if tuple(sorted((g[r],y) for r,y in S))==S]
        def ub(f):return 0 if rk[f]<2 else (c if f==l else 4-c) if rk[f]==2 else Y.get(f,2)
        b={h:max([0]+[v for r,v in S if sub(r,h)]+[
            v+w-ub(r&s) for (r,v),(s,w) in combinations(S,2) if sub(r|s,h)]) for h in H}
        q0=qval(l,c,Y,b);weights={}
        for h,t in b.items():
            if t==4:continue
            weights[h]=qval(l,c,Y,{**b,h:4})-q0
        lits=[(hid[h] if w>0 else -hid[h]) for h,w in weights.items() for _ in range(abs(w))]
        limit=-1-q0-sum(min(0,w) for w in weights.values())
        cls=list(common)+[[hid[h]] for h in H if b[h]==4]
        cls.extend([-hid[h] for h in T] for u in L if u!=l for T in disj[u])
        for r in R:
            u=ub(r)
            for k in range(len(hs[r])+1):
                for T in combinations(hs[r],k):
                    if sum(max(0,(4 if h in T else b[h])-u) for h in hs[r])>8-u:
                        cls.append([-hid[h] for h in T])
        if limit<0:cls.append([])
        elif limit<len(lits):cls+=CardEnc.atmost(lits,bound=limit,top_id=len(H),encoding=EncType.totalizer).clauses
        lb=np.zeros(n,dtype=np.int64); ub0=np.full(n,8,dtype=np.int64)
        lb[ids[E]]=8
        for f in [0]+P+L+R:ub0[ids[f]]=ub(f)
        for f,v in [(l,c)]+list(S):lb[ids[f]]=v
        for h in H:lb[ids[h]]=b[h];ub0[ids[h]]=4
        state="exhausted"
        with Solver(name='g4',bootstrap_with=cls) as sol:
            while sol.solve():
                if monotonic()-start>=275:state="timed";break
                m=set(sol.get_model());lo=lb.copy();hi=ub0.copy()
                for h in weights:
                    if hid[h] in m:lo[ids[h]]=4
                    else:hi[ids[h]]=3
                assert qval(l,c,Y,{h:4 if hid[h] in m else b[h] for h in H})<=-1
                res=linprog(np.r_[obj,10000.],A_ub=Ae,b_ub=b0,
                            bounds=list(zip(lo,hi))+[(0,None)],method="highs")
                assert res.success
                cv=cert(res,lo,hi)
                if cv is None or cv[0]<0:
                    state="unresolved"
                    if first is None:first=(S,sorted(h for h in weights if hid[h] in m),float(res.x[root]),float(res.x[-1]))
                    break
                val,v,d=cv
                checks["infeasible" if val>0 else "zero flow"]+=1
                baseline=int(np.minimum(v*lb,v*ub0).sum()-b0@((np.zeros(len(b0),dtype=int)))) if False else val
                gains=[]
                for h in weights:
                    j=ids[h]
                    gain=int(max(v[j],0)*(lo[j]-lb[j])+min(v[j],0)*(hi[j]-ub0[j]))
                    if gain:gains.append((gain,h,1 if hid[h] in m else -1))
                needed=sum(x[0] for x in gains)-val
                core=[];gain=0
                for a,h,s in sorted(gains,reverse=True):
                    if gain>=needed:break
                    gain+=a;core.append((h,s))
                assert gain>=needed
                for t in {tuple(sorted(-s*hid[g[h]] for h,s in core)) for g in group}:sol.add_clause(t)
        cnt[state,0]+=1;cnt[state,1]+=len(O)
    print("line, height",l,c,"orbits / labelled per line",{s:(cnt[s,0],cnt[s,1]) for s,_ in cnt},
          "unprocessed",len(seeds),"exact LP certs",dict(checks),"first unresolved",first,
          "seconds",round(monotonic()-start,1),flush=True)
```

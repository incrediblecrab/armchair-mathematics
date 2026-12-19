```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, csr_matrix
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

E=255
def sub(x,y): return x&y==x
def rf(s):
    v={0}
    for i in range(1,8):
        if s>>(i-1)&1: v|={u^i for u in v}
    return min(3,len(v).bit_length()-1+bool(s&128))
rk=[s.bit_count()+rf(E^s)-3 for s in range(256)]
fl=[f for f in range(256) if all(rk[f]<rk[f|1<<i] for i in range(8) if not f>>i&1)]
P,L,R,H=[[f for f in fl if rk[f]==k] for k in range(1,5)]
ids={f:i for i,f in enumerate(fl)}; hid={h:i+1 for i,h in enumerate(H)}
I={(p,b):[g for g in fl if p!=g!=b and sub(p,g) and sub(g,b)] for p,b in combinations(fl,2) if sub(p,b)}
n=len(fl); rows=[]; rhs=[]
def row(terms,b=0):
    d=Counter()
    for j,w in terms:d[j]+=w
    rows.append(d);rhs.append(b)
def new():
    global n
    n+=1
    return n-1
root=new(); inc=defaultdict(list); inc[0,E].append(root)
for (p,b),gs in sorted(I.items(),key=lambda t:rk[t[0][0]]-rk[t[0][1]]):
    incoming=[(j,1) for j in inc[p,b]]
    if not gs:row([(ids[p],1),(ids[b],-1)])
    elif rk[b]-rk[p]==2:
        row(incoming+[(ids[g],1) for g in gs]+[(ids[p],1-len(gs)),(ids[b],-1)])
    else:
        atoms=[g for g in gs if rk[g]==rk[p]+1]
        js=[new() for a in atoms]
        eq=[(j,1) for j in js]+[(ids[p],1),(ids[b],-1)]
        row(eq);row([(j,-w) for j,w in eq])
        flows=[]
        for g in gs:
            f=new();flows.append(f)
            row([(f,1),(ids[g],1),(ids[p],-1)]+[(j,-1) for a,j in zip(atoms,js) if sub(a,g)])
            if rk[g]-rk[p]>=2:inc[p,g].append(f)
            if rk[b]-rk[g]>=2:inc[g,b].append(f)
        row(incoming+[(f,-1) for f in flows])
for h in H:row([(ids[h],1)],7)
for l in L:
    for r in R:
        if rk[l|r]==5:row([(ids[l],1),(ids[r],1)],7)
for T in combinations(L,3):
    if all(not(x&y) for x,y in combinations(T,2)):row([(ids[x],1) for x in T],7)
ii=[];jj=[];vv=[]
for i,d in enumerate(rows):
    for j,w in d.items():
        if w:ii.append(i);jj.append(j);vv.append(w)
A=coo_matrix((vv,(ii,jj)),shape=(len(rows),n),dtype=np.int64).tocsr()
b0=np.array(rhs,dtype=np.int64)
Ae=hstack([A,csr_matrix(-np.ones((len(rows),1)))],format='csr')
obj=np.zeros(n,dtype=np.int64);obj[root]=-1
perms=[]
for x,y,z in permutations(range(1,8),3):
    if x^y==z:continue
    img=[(x if i&1 else 0)^(y if i&2 else 0)^(z if i&4 else 0) for i in range(1,8)]+[8]
    perms.append([sum(1<<(j-1) for i,j in enumerate(img) if f>>i&1) for f in range(256)])
def orbit(T):return {tuple(sorted(g[l] for l in T)) for g in perms}
branches=[(4,(129,))]
for k in (4,3,2,1):
    ss={T for T in combinations(L,k) if all(not(x&y) for x,y in combinations(T,2))}
    while ss:
        T=min(ss);ss-=orbit(T);branches.append((2,T))
print("branch counts",Counter((c,len(T)) for c,T in branches),flush=True)

common=[]
for p in P:
    h4=[h for h in H if sub(p,h) and h.bit_count()==4]
    for k in (3,5,7):
        for S in combinations(h4,k):
            if all(2*sum(bool(h&q) for h in S)<k for q in P if q!=p):
                common.append([-hid[h] for h in S])
def dual(res,lo,hi,target):
    # Sparse exact arithmetic avoids overflow even for large common denominators.
    ws=[(i,Fraction(float(-v)).limit_denominator(100000)) for i,v in enumerate(res.ineqlin.marginals) if v<0]
    den=lcm(*(x.denominator for i,x in ws))
    v=Counter({root:-den} if target else {})
    const=0
    for i,a in ws:
        t=a.numerator*(den//a.denominator)
        const+=t*int(b0[i])
        for j,w in rows[i].items():v[j]+=t*w
    val=sum(k*int((lo if k>=0 else hi)[j]) for j,k in v.items())-const
    return val,v,den
start=monotonic()
for c,T in branches:
    if monotonic()-start>267:break
    grp=[g for g in perms if tuple(sorted(g[l] for l in T))==T]
    lb=np.zeros(n,dtype=np.int64);ub=np.full(n,8,dtype=np.int64);lb[ids[E]]=8
    for f in [0]+P:ub[ids[f]]=0
    for l in L:ub[ids[l]]=int(c==2)
    for l in T:lb[ids[l]]=ub[ids[l]]=c
    for r in R:
        lb[ids[r]]=c*sum(sub(l,r) for l in T)
        ub[ids[r]]=max(2,lb[ids[r]])
    m={h:sum(sub(l,h) for l in T) for h in H}
    for h in H:lb[ids[h]]=c*m[h];ub[ids[h]]=4
    if c==2:
        q0=35-10*len(T)
        wt={h:m[h]-1 for h in H}
    else:
        # D0=4 alpha+4 U_l; chi(-D0)=4 by the pencil relation U_l^2=0.
        q0=4;wt={h:-int(m[h]==0) for h in H}
    cls=common.copy()+[[hid[h]] for h in H if lb[ids[h]]==4]
    for p in L+R:
        u=int(ub[ids[p]])
        hh=[h for h in H if sub(p,h)]
        for k in range(2,min(len(hh),4)+1):
            if k*(4-u)<=8-u:continue
            for S in combinations(hh,k):
                if all(x&y==p for x,y in combinations(S,2)):
                    cls.append([-hid[h] for h in S])
    lits=[hid[h] if w>0 else -hid[h] for h,w in wt.items() for _ in range(abs(w))]
    lim=-1-q0-sum(min(w,0) for w in wt.values())
    if lim<0:cls.append([])
    elif lim<len(lits):cls+=CardEnc.atmost(lits,bound=lim,top_id=len(H),encoding=EncType.totalizer).clauses
    cnt=Counter();first=None;status="exhausted"
    with Solver(name='g4',bootstrap_with=cls) as sol:
        while sol.solve():
            if monotonic()-start>267:status="time limit";break
            model=set(sol.get_model());lo=lb.copy();hi=ub.copy()
            for h in H:
                if hid[h] in model:lo[ids[h]]=4
                else:hi[ids[h]]=3
            # First solve without elastic rows to avoid degenerate penalized duals.
            res=linprog(obj,A_ub=A,b_ub=b0,bounds=list(zip(lo,hi)),method="highs")
            if res.status==2:
                res=linprog(np.r_[np.zeros(n),1.],A_ub=Ae,b_ub=b0,bounds=list(zip(lo,hi))+[(0,None)],method="highs")
                assert res.success
                val,v,d=dual(res,lo,hi,False)
                if val<=0:status="no exact phase-I cert";break
                need=1;cnt["infeasible"]+=1
            else:
                assert res.success
                val,v,d=dual(res,lo,hi,True)
                if val<0:
                    status="unresolved"
                    first=(sorted(h for h in H if hid[h] in model),round(-res.fun,8),str(Fraction(-val,d)))
                    break
                need=0;cnt["flow<=0"]+=1
            gains=[]
            for h in H:
                j=ids[h];w=v[j]
                gain=max(w,0)*int(lo[j]-lb[j])+min(w,0)*int(hi[j]-ub[j])
                if gain:gains.append((gain,h,1 if hid[h] in model else -1))
            threshold=sum(a for a,_,_ in gains)-val+need
            core=[];gain=0
            for a,h,s in sorted(gains,reverse=True):
                if gain>=threshold:break
                gain+=a;core.append((h,s))
            assert gain>=threshold
            for clause in {tuple(sorted(-s*hid[g[h]] for h,s in core)) for g in grp}:sol.add_clause(clause)
    print(c,T,"labelled",len(orbit(T)),status,dict(cnt),first,round(monotonic()-start,1),flush=True)
```

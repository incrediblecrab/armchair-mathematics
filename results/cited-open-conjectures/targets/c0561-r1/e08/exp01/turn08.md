```python
from itertools import permutations, product
from math import comb, lcm
from fractions import Fraction as Q
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Rank-aware six-plus-three certificate for every subfamily of the nine-point
# four-layer, without block symmetry. A hole now has a known exact fiber.
pc = int.bit_count
def subs(x):
    y=x
    while True:
        yield y
        if not y: break
        y=(y-1)&x

def six(rank):
    layer=[x for x in range(64) if pc(x)==rank]
    index={x:i for i,x in enumerate(layer)}
    n=len(layer)
    perms=np.array([[index[sum(1<<p[j] for j in range(6) if x>>j&1)] for x in layer]
                    for p in permutations(range(6))],dtype=np.int32)
    # Label every subset orbit once, using images of just its representative.
    seen=np.zeros(1<<n,dtype=bool)
    reps=[]
    for a in range(1<<n):
        if seen[a]: continue
        reps.append(a)
        sel=[i for i in range(n) if a>>i&1]
        images=(1<<perms[:,sel]).sum(axis=1)
        seen[images]=True
    A=np.array(reps,dtype=np.int32)
    entries=[]
    for x in range(64):
        s=pc(x)
        if s>min(rank,6-rank):continue
        sh=np.ones(len(A),bool)
        for z in subs(x):
            m=sum(1<<j for j,y in enumerate(layer) if x&y==z)
            sh&=(A&m)!=0
        # T=0,1,2 means respectively: complement covered; complement
        # uncovered; at least one of its codimension-one subsets uncovered.
        co=63^x
        def uncovered(y):
            return (A&sum(1<<j for j,u in enumerate(layer) if u&y==y))==0
        T=uncovered(co).astype(int)
        for i in range(6):
            if co>>i&1:T=np.maximum(T,2*uncovered(co^(1<<i)))
        entries.append((s,sh,T))
    return A,entries

bank=[six(4-k) for k in range(4)]
print("uniform six-point fiber orbits by outside rank",[len(a) for a,_ in bank],flush=True)

keys=[]
def var(key):
    keys.append(key);return len(keys)-1
g=[var(("member",k)) for k in range(4)]
q={}
for k,(A,entries) in enumerate(bank):
    for s,sh,T in entries:
        for t in set(T[sh]):
            if (s,k,int(t)) not in q:q[s,k,int(t)]=var(("q",s,k,int(t)))
v={(s,j):var(("v",s,j)) for s in range(4) for j in range(min(3,4-s)+1)}
d={(s,h):var(("d",s,h)) for s in (1,2,3) for h in ("I","O") if h=="I" or s>1}
rows=[];rhs=[]
def add(terms,b=0):
    a={}
    for i,w in terms:a[i]=a.get(i,0)+w
    rows.append(tuple(sorted((i,w) for i,w in a.items() if w)));rhs.append(b)
add([(g[k],-comb(4,k)*comb(5,3-k)) for k in range(4)],-84)
for m,W in enumerate([1,8,27,48,42]):
    add([(i,comb(6,s)*comb(3,j)) for (s,j),i in v.items() if s+j==m],W)
for (s,h),i in d.items():add([(i,1),(v[s,4-s],-1)])
for s,k,t in q:
    if (s,k,t+1) in q:add([(q[s,k,t+1],1),(q[s,k,t],-1)])
for k,(A,ent) in enumerate(bank):
    R=[[(g[k],pc(int(a)))] for a in A]
    for s,sh,T in ent:
        for j in np.flatnonzero(sh):
            R[j].append((q[s,k,int(T[j])],-1))
    for terms in R:add(terms)

for s in range(4):
    allowed=[u for u in range(8) if any((s,pc(u),t) in q for t in range(3))]
    for pat in range(1,1<<len(allowed)):
        P=[u for j,u in enumerate(allowed) if pat>>j&1]
        Sh=[y for y in range(8) if len({u&y for u in P})==1<<pc(y)]
        F=[y for y in Sh if s+pc(y)==4]
        for marks in product(*[[None,"I"]+[1<<i for i in range(3) if not y>>i&1] for y in F]):
            terms=[(v[s,pc(y)],-1) for y in Sh if (s,pc(y)) in v]
            need={u:0 for u in P}
            for y,h in zip(F,marks):
                if h is None:continue
                co=7^y;outs=co if h=="I" else co^h
                terms.append((d[s,"I" if h=="I" else "O"],1))
                for u in P:
                    if u&outs==outs:need[u]=max(need[u],2 if h=="I" else 1)
            for u in P:
                choices=[t for t in range(need[u],3) if (s,pc(u),t) in q]
                if not choices:break
                terms.append((q[s,pc(u),min(choices)],1))
            else:add(terms)
unique=set(zip(rows,rhs));rows=[];rhs=[]
for r,b in sorted(unique):rows.append(r);rhs.append(b)
rr=[];cc=[];dd=[]
for j,row in enumerate(rows):
    for i,w in row:rr.append(j);cc.append(i);dd.append(w)
M=sparse.coo_matrix((dd,(rr,cc)),shape=(len(rows),len(keys)),dtype=np.int64).tocsr()
b=np.array(rhs,dtype=np.int64)
# Objective scaled by 5: conditional on an X split, a fixed omitted point
# of its complement is inside with probability (6-s)/5.
c=np.zeros(len(keys),dtype=np.int64)
for (s,h),i in d.items():c[i]=-2*comb(6,s)*comb(3,4-s)*(6-s if h=="I" else s-1)
bounds=[((None,None) if key[0] in ("member","q") else (0,None)) for key in keys]
res=linprog(c,A_ub=M,b_ub=b,bounds=bounds,method="highs")
print(M.shape,res.message,flush=True)
if res.success:
    for den in [120,10000,1000000]:
        x=[Q(float(a)).limit_denominator(den) for a in res.x]
        errors=[sum(w*x[i] for i,w in row)-u for row,u in zip(rows,rhs)]
        if max(errors)<=0 and all(a>=0 for a,z in zip(x,bounds) if z[0]==0):
            print("exact uniform D/t coefficient",-sum(int(a)*z for a,z in zip(c,x))/5,
                  "max rational residual",max(errors),"denominator",lcm(*(z.denominator for z in x)))
            print("nonzero variables",[(k,str(z)) for k,z in zip(keys,x) if z])
            break
    else:print("not rationally certified",res.fun)
    y=[Q(float(a)).limit_denominator(10**6) for a in res.ineqlin.marginals]
    lhs=[Q(0) for _ in keys]
    for row,z in zip(rows,y):
        for i,w in row:lhs[i]+=z*w
    if all(z<=0 for z in y) and all(lhs[i]==int(c[i]) if bounds[i][0] is None
                                    else lhs[i]<=int(c[i]) for i in range(len(keys))):
        print("exact ceiling for this certificate template",-sum(int(u)*z for u,z in zip(rhs,y))/5)
```

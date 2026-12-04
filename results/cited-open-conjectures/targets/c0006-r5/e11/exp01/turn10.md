```python
from itertools import combinations, islice, combinations_with_replacement
from collections import Counter
from math import comb
from time import monotonic
import numpy as np
from pysat.solvers import Glucose4, Minisat22
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Instead of a Hamming ball, free every edge incident to either of two
# inserted vertices. The preserved ordered 37-vertex graph is obtained
# by deleting one arbitrary vertex of the verified 38-vertex seed.
start=monotonic()
m=38
R=np.zeros((m,m),dtype=bool)
for i,j in combinations(range(m),2): R[i,j]=R[j,i]=(j-i>=6)
for i,js in [(1,[36,37]),(2,[8,9]),(3,[9]),(4,[7,8,9,36,37]),
             (5,[7,8,9,10,36,37]),(31,[36,38]),(32,[36,37,38]),(33,[36,37])]:
    for j in js: R[i-1,j-1]=R[j-1,i-1]=not R[i-1,j-1]
assert R.sum()==1058
patterns=[(False,[(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(0,6)]),
          (True,[(0,6),(1,6),(1,5),(2,5),(2,4),(3,4)])]
def chunks(it,size=32768):
    while batch:=list(islice(it,size)):
        yield np.asarray(batch,dtype=np.int16)

# A forbidden copy with exactly one new vertex induces a clause of width
# one or two on its star. For each such clause and insertion slot, store
# the intersection of its witnesses' old vertices: deleting d destroys
# that clause iff EVERY witness contains d.
ALL=(1<<m)-1
W=np.full((2,m+1,m,m),ALL,dtype=np.uint64)
roles=[]
for blue,P in patterns:
    for h in range(7):
        old=lambda u:u-(u>h)
        rest=[(old(i),old(j)) for i,j in P if h not in (i,j)]
        nbr=sorted(old(j if i==h else i) for i,j in P if h in (i,j))
        roles.append((int(blue),h,rest,(nbr[0],nbr[-1])))
bits=np.array([1<<i for i in range(m)],dtype=np.uint64)
for X in chunks(combinations(range(m),6)):
    masks=np.bitwise_or.reduce(bits[X],axis=1)
    for blue,h,rest,(u,v) in roles:
        ok=np.ones(len(X),dtype=bool)
        for i,j in rest: ok &= R[X[:,i],X[:,j]]!=blue
        if not ok.any(): continue
        Y=X[ok]; M=masks[ok]
        lo=Y[:,h-1]+1 if h else np.zeros(len(Y),dtype=int)
        hi=Y[:,h] if h<6 else np.full(len(Y),m,dtype=int)
        for t in range(int(lo.min()),int(hi.max())+1):
            sel=(lo<=t)&(t<=hi)
            np.bitwise_and.at(W[blue,t],(Y[sel,u],Y[sel,v]),M[sel])
print("one-star paper clauses indexed in",round(monotonic()-start,2),"s",flush=True)

def units(d,t):
    C=[]
    for blue in [0,1]:
        w=W[blue,t]
        ok=w!=ALL if d is None else (w & np.uint64(1<<d))==0
        for i,j in zip(*ok.nonzero()):
            s=1 if blue else -1
            u,v=s*(int(i)+1),s*(int(j)+1)
            C.append([u] if u==v else [u,v])
    return C

def rup(C,proof):
    with Minisat22(bootstrap_with=C) as ck:
        steps=0
        for line in list(proof)+["0"]:
            if not line or line.startswith("d"): continue
            row=list(map(int,line.split()))
            assert row.pop()==0
            assert not ck.propagate(assumptions=[-v for v in row])[0]
            steps+=1
            if not row: return steps
            ck.add_clause(row)
    raise AssertionError("no contradiction")

star={}; one_uns=0; proofsteps=0
for d in [None]+list(range(m)):
    slots=[t for t in range(m+1) if d is None or t!=d+1]
    viable={}
    for t in slots:
        C=units(d,t)
        with Glucose4(bootstrap_with=C,with_proof=True) as sol:
            if sol.solve(): viable[t]=C
            else:
                proofsteps+=rup(C,sol.get_proof())
                one_uns+=1
    star[d]=viable
    if d is None:
        print("intact seed: viable insertion slots before imposing cover",list(viable),flush=True)
print("37-core viable slot counts in deleted vertex order",
      [len(star[d]) for d in range(m)],"checked 2-SAT UNSATs",one_uns,
      "RUP steps",proofsteps,flush=True)

def extension(d,slots):
    old=[i for i in range(m) if i!=d]
    order=[]
    for t in range(m+1):
        order.extend(m+s for s,g in enumerate(slots) if g==t)
        if t in old: order.append(t)
    n=len(order)
    assert n==39
    where={v:i for i,v in enumerate(order)}
    E={}; p=IDPool()
    for i,j in combinations(range(n),2):
        u,v=order[i],order[j]
        if max(u,v)>=m: E[i,j]=p.id()
    C=[]
    # Carry the exact, precomputed one-star clauses into the two-star search.
    for s,t in enumerate(slots):
        def remap(l):
            i,j=sorted([where[m+s],where[abs(l)-1]])
            return E[i,j] if l>0 else -E[i,j]
        C.extend([remap(l) for l in cl] for cl in star[d][t])
    Q=[p.id() for i in range(n)]
    C.extend(CardEnc.equals(Q,bound=6,vpool=p,encoding=EncType.seqcounter).clauses)
    # Select q4 by the fourth prefix-count threshold.
    T={}
    for i in range(1,n+1):
        for h in range(1,min(4,i)+1):
            u=T[i,h]=p.id(); v=T.get((i-1,h)); x=Q[i-1]
            vv=[v] if v else []
            if v: C.append([-v,u])
            if h==1: C.append([-x,u])
            else: C.append([-T[i-1,h-1],-x,u])
            C.append([-u,x]+vv)
            if h>1: C.append([-u,T[i-1,h-1]]+vv)
    L=[p.id() for i in range(n)]; H=[p.id() for i in range(n)]
    for i in range(n):
        C.extend([[-L[i],-Q[i]],[-H[i],-Q[i]]])
        if (i,4) in T: C.extend([[-L[i],-T[i,4]],[-H[i],T[i,4]]])
        else: C.append([-H[i]])
    for i,j in combinations(range(n),2):
        if (i,j) in E: C.append([-E[i,j],L[i],H[j]])
        elif R[order[i],order[j]]: C.append([L[i],H[j]])
    return order,where,E,Q,C

def direct(M):
    mc=ap=0
    for X in chunks(combinations(range(len(M)),7),65536):
        for blue,P in patterns:
            ok=np.ones(len(X),dtype=bool)
            for i,j in P: ok&=M[X[:,i],X[:,j]]!=blue
            if blue: ap+=int(ok.sum())
            else: mc+=int(ok.sum())
    return mc,ap

# For two added vertices all remaining pattern clauses use both. Cache
# role templates by slot pair in the ORIGINAL 38-order. Five old vertices
# suffice, and deleting d just filters their witness masks.
from functools import lru_cache
X5=np.asarray(list(combinations(range(m),5)),dtype=np.int16)
M5=np.bitwise_or.reduce(bits[X5],axis=1)
roles2=[]
for blue,P in patterns:
    for h,k in combinations(range(7),2):
        old=lambda u:u-(u>h)-(u>k)
        rest=[(old(i),old(j)) for i,j in P if i not in (h,k) and j not in (h,k)]
        ok=np.ones(len(X5),dtype=bool)
        for i,j in rest: ok &= R[X5[:,i],X5[:,j]]!=blue
        free=[]
        for i,j in P:
            if i not in (h,k) and j not in (h,k): continue
            f=lambda u:5 if u==h else 6 if u==k else old(u)
            free.append((f(i),f(j)))
        roles2.append((blue,h,k,X5[ok],M5[ok],free))
@lru_cache(maxsize=24)
def clauses2(t,z):
    result={}
    for blue,h,k,X,M,free in roles2:
        # h old vertices precede the first insertion and k-1 the second.
        sel=np.ones(len(X),dtype=bool)
        for num,slot in ((h,t),(k-1,z)):
            if num: sel &= X[:,num-1]<slot
            if num<5: sel &= X[:,num]>=slot
        Y=X[sel]; mask=M[sel]
        if not len(Y): continue
        # Encode fixed names: 1..38 for star 0, 39..76 for star 1,
        # and 77 for the joining edge, independent of order and deletion.
        cols=[]
        for i,j in free:
            if min(i,j)>=5: col=np.full(len(Y),77,dtype=np.int16)
            else: col=Y[:,min(i,j)]+1+38*(max(i,j)-5)
            cols.append(col if blue else -col)
        A=np.sort(np.stack(cols,axis=1),axis=1)
        vals,inv=np.unique(A,axis=0,return_inverse=True)
        agg=np.full(len(vals),ALL,dtype=np.uint64)
        np.bitwise_and.at(agg,inv.ravel(),mask)
        for row,v in zip(vals.tolist(),agg.tolist()):
            key=tuple(row)
            result[key]=result.get(key,ALL)&v
    return result

jobs=[(None,(t,)) for t in star[None]]
jobs.extend((d,ts) for d in range(m) for ts in combinations_with_replacement(star[d],2))
total=38*comb(39,2)
print("two-star placements",total,"excluded already by one-star certificates",
      total-(len(jobs)-len(star[None])),"remaining exact jobs",len(jobs),flush=True)
jobs.sort(key=lambda job:(len(job[1]),job[1],-1 if job[0] is None else job[0]))
stats=Counter()
for d,ts in jobs:
    if monotonic()-start>267: break
    order,where,E,Q,C=extension(d,ts)
    if len(ts)==2:
        def cv(l):
            x=abs(l)-1
            u,v=(38,39) if x==76 else (x%38,38+x//38)
            a,b=sorted((where[u],where[v]))
            return E[a,b] if l>0 else -E[a,b]
        C.extend([cv(l) for l in cl] for cl,mask in clauses2(*ts).items() if not (mask>>d)&1)
    with Glucose4(bootstrap_with=C,with_proof=True) as sol:
        ans=sol.solve()
        if not ans:
            proofsteps+=rup(C,sol.get_proof()); stats[len(ts)]+=1
            continue
        pos=set(x for x in sol.get_model() if x>0)
    q=[i for i,u in enumerate(Q) if u in pos]
    M=np.zeros((39,39),dtype=bool)
    for i,j in combinations(range(39),2):
        M[i,j]=M[j,i]=(E[i,j] in pos if (i,j) in E else R[order[i],order[j]])
    red=[(i+1,j+1) for i,j in combinations(range(39),2) if M[i,j]]
    assert len(q)==6 and all((i<q[3] and i not in q) or (j>q[3] and j not in q)
                            for i,j in combinations(range(39),2) if M[i,j])
    counts=direct(M)
    assert counts==(0,0),(d,ts,counts)
    print("COUNTEREXAMPLE Q",[i+1 for i in q],"red",red,
          "seven-subsets",comb(39,7),"MC7/AP7",counts,flush=True)
    raise SystemExit
print("additional checked UNSATs by number of stars",dict(stats),
      "pending jobs",len(jobs)-sum(stats.values()),"total RUP steps",proofsteps,
      "seconds",round(monotonic()-start,1),flush=True)
```

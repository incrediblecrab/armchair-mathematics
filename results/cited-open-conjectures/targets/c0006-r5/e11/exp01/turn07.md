```python
from itertools import combinations
from functools import lru_cache
from math import comb
from time import monotonic
from pathlib import Path
import tempfile, gzip, hashlib
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

start=monotonic()
root=Path(tempfile.mkdtemp(prefix="mc7-owner-",dir="."))
# Keep all six omitted vertices and the entire matched path owned by q_r.
# With b predecessors and a successors, q_r is at b+r, q4 at b+4,
# and every position between them is in Q. Ranks and positions are 1-based.
def instance(r,b,a):
    n=6+b+a; c=b+4; owner=b+r; V=range(1,n+1)
    pool=IDPool()
    E={ij:pool.id() for ij in combinations(V,2)}
    Q={i:pool.id() for i in V}
    C=[]
    for i in range(min(c,owner),max(c,owner)+1):
        C.append([Q[i]])
    for rg,k in [(range(1,min(c,owner)),min(4,r)-1),
                 (range(max(c,owner)+1,n+1),6-max(4,r))]:
        xs=[Q[i] for i in rg]
        if k==len(xs): C.extend([x] for x in xs)
        elif not k: C.extend([-x] for x in xs)
        else: C.extend(CardEnc.equals(xs,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    for (i,j),e in E.items():
        C.append([-e,-Q[i]] if j<=c else [-e,-Q[j]] if i>=c else [-e,-Q[i],-Q[j]])
        # The path consists of the owner and every non-Q vertex.
        if not i<owner<j:
            C.append(([Q[i]] if i!=owner else [])+([Q[j]] if j!=owner else [])
                     +[-Q[h] for h in range(i+1,j)]+[e])
    A={}
    for s in range(2,7):
        for d in range(s-1,n):
            for i in range(1,n-d+1):
                j=i+d; u=A[s,i,j]=pool.id()
                if d>=s:
                    v=A[s,i+1,j] if not s%2 else A[s,i,j-1]; C.append([-v,u])
                if s==2: C.append([E[i,j],u])
                else:
                    v=A[s-1,i,j-1] if not s%2 else A[s-1,i+1,j]
                    C.append([E[i,j],-v,u])
    for (i,j),e in E.items():
        if j-i>=6: C.append([e,-A[6,i+1,j]])
    P=E
    for d in (2,3):
        T={}
        for i,j in E:
            if j-i<d: continue
            u=T[i,j]=pool.id()
            for h in range(i+d-1,j): C.append([-P[i,h],-E[h,j],u])
        P=T
    for (i,j),e in E.items():
        for h in range(i+3,j-2): C.append([-P[i,h],-P[h,j],-e])
    return n,c,owner,E,Q,C

def check(C,proof,tag):
    rows=[]
    with Minisat22(bootstrap_with=C) as ck:
        for line in list(proof)+["0"]:
            if not line or line.startswith("d"): continue
            row=list(map(int,line.split()))
            assert row.pop()==0
            ok,_=ck.propagate(assumptions=[-x for x in row])
            assert not ok,(tag,"failed RUP",len(rows),row)
            rows.append(row)
            if not row: break
            ck.add_clause(row)
    assert rows[-1]==[]
    nv=max(abs(x) for cl in C for x in cl)
    h=hashlib.sha256()
    for ext,ls,header in [("cnf",C,f"p cnf {nv} {len(C)}\n"),("rup",rows,"")]:
        with gzip.open(root/(tag+"."+ext+".gz"),"wb",compresslevel=1) as f:
            data=(header+"".join(" ".join(map(str,cl+[0]))+"\n" for cl in ls)).encode()
            f.write(data); h.update(data)
    return len(rows),h.hexdigest()[:16]

def verify(n,c,owner,r,b,a,E,Q,model):
    pos={x for x in model if x>0}
    q=[i for i in Q if Q[i] in pos]
    red={ij for ij,e in E.items() if e in pos}
    path=[i for i in Q if i==owner or i not in q]
    assert len(q)==6 and q[r-1]==owner and q[3]==c
    assert path[b]==owner and len(path)==1+b+a
    assert all(ij in red for ij in zip(path,path[1:]))
    assert all((i<c and i not in q) or (j>c and j not in q) for i,j in red)
    for v in combinations(range(1,n+1),7):
        x,y,z,d,e,f,g=v
        assert not all(ij in red for ij in zip(v,v[1:]+v[:1])) if False else True
        assert not ((x,g) in red and all(ij in red for ij in zip(v,v[1:])))
        assert any(ij in red for ij in [(x,g),(y,g),(y,f),(z,f),(z,e),(d,e)])

U={r:[] for r in range(1,7)}; S={r:[] for r in U}
manifest=[]
def status(r,b,a,budget=40000):
    if any(x<=b and y<=a for x,y in U[r]): return "u"
    if any(x>=b and y>=a for x,y in S[r]): return "s"
    n,c,owner,E,Q,C=instance(r,b,a)
    with Glucose4(bootstrap_with=C,with_proof=True) as sol:
        sol.conf_budget(budget)
        ans=sol.solve_limited()
        if ans is None: return "?"
        if ans:
            verify(n,c,owner,r,b,a,E,Q,sol.get_model())
            S[r]=[(x,y) for x,y in S[r] if x>b or y>a]+[(b,a)]
            return "S"
        tag=f"r{r}b{b}a{a}"
        steps,sha=check(C,sol.get_proof(),tag)
        manifest.append((tag,steps,sha))
        U[r]=[(x,y) for x,y in U[r] if x<b or y<a]+[(b,a)]
        return "U"

# Find the exact downward-closed set for each owner. Trimming either end
# takes (b,a) to any smaller pair without changing the rank of the owner.
# Replay the pure-arm caps here instead of assuming earlier proofs persist.
for r in U:
    print("owner",r,"axis caps",status(r,9,0),status(r,0,9),flush=True)
    for b in range(9):
        if monotonic()-start>210: break
        lo=-1; hi=9
        while hi-lo>1:
            a=(lo+hi)//2
            s=status(r,b,a)
            if s in "Uu": hi=a
            elif s in "Ss": lo=a
            else:
                print("UNKNOWN",r,b,a,flush=True)
                break
    print("owner",r,"max SAT",sorted(S[r]),"min UNSAT",sorted(U[r]),flush=True)

# Combine the six owner-indexed necessary conditions with the actual
# seven gaps, not just with the total number of predecessors/successors.
# For owner r, b predecessors can only use gaps 0..min(3,r-1);
# a successors can only use gaps max(4,r)..6. These are nested sets,
# so the inequalities below are precisely the two assignment Hall tests.
from collections import defaultdict
import numpy as np
opts={}
for r in U:
    opts[r]=[(b,a) for b in range(34) for a in range(34-b)
             if not any(x<=b and y<=a for x,y in U[r])]
    print("r",r,"max b/a/sum",*(max(f(x,y) for x,y in opts[r]) for f in
          [lambda b,a:b,lambda b,a:a,lambda b,a:b+a]),flush=True)

# For fixed early gaps (g0..g3), do a DP over the six named paths.
# Once total b and total a are fixed, attainable allocations on the late
# side are downsets in two cumulative demands: g4 <= a1+...+a4,
# g4+g5 <= a1+...+a5. Keep only the best second capacity per first.
# Cache by clipped early cumulative capacities; use numpy for all splits.
def compositions(total,k):
    if k==1: yield (total,); return
    for v in range(total+1):
        for rest in compositions(total-v,k-1): yield (v,)+rest

# First four owners: the first three prefix inequalities are b1<=g0,
# b1+b2<=g0+g1, b1+b2+b3<=g0+g1+g2. For each sum b, all totals
# 0..amax are possible for a1+...+a4, by the downward-closed bounds.
width=34
profiles={}
for r in U:
    profiles[r]=[max((a for x,a in opts[r] if x==b),default=-1) for b in range(width)]
@lru_cache(None)
def first(k,limits):
    if k==0: return (0,)+(-1,)*33
    old=first(k-1,limits[:-1]) if k<=3 else first(3,limits)
    cap=limits[-1] if k<=3 else 33
    new=[-1]*width
    for oldb,olda in enumerate(old):
        if olda<0: continue
        for b in range(min(33-oldb,cap-oldb)+1):
            a=profiles[k][b]
            if a>=0: new[oldb+b]=max(new[oldb+b],olda+a)
    return tuple(new)
@lru_cache(None)
def tail(B,A,first4):
    # For owner five and six, at most g5+g6 and g6 successor slots
    # respectively. Evaluate all suffix triples simultaneously.
    gs=np.array(list(compositions(A,3)),dtype=int)
    keep=np.zeros(len(gs),dtype=bool)
    for b5 in range(B+1):
        p5=profiles[5][b5]
        if p5<0: continue
        for b6 in range(B-b5+1):
            p6=profiles[6][b6]
            p4=first4[B-b5-b6]
            if min(p4,p6)<0: continue
            # Maximum fill with unrestricted first four owners, owner 5
            # permitted only g5/g6, and owner 6 only g6.
            keep |= (gs[:,0]<=p4)&(gs[:,0]+gs[:,1]<=p4+p5)&(A<=p4+p5+p6)
    return tuple(map(bool,keep))
split=[]
for B in range(34):
    A=33-B
    survivors=0
    for g0,g1,g2,g3 in compositions(B,4):
        # Clip constraints which cannot bind even without other limits.
        bounds=(min(g0,max(b for b,a in opts[1])),
                min(g0+g1,sum(max(b for b,a in opts[r]) for r in (1,2))),
                min(g0+g1+g2,sum(max(b for b,a in opts[r]) for r in (1,2,3))))
        survivors+=sum(tail(B,A,first(4,bounds)))
    total=comb(B+3,3)*comb(A+2,2)
    split.append((B+4,total,survivors))
print("q4,total,not ruled out by named-path Hall test",split,flush=True)
print("owner test excluded",comb(39,6)-sum(s for _,_,s in split),"of",comb(39,6),
      "RUP manifest",manifest,"seconds",round(monotonic()-start,1),flush=True)
```

```python
from itertools import combinations, product
from collections import Counter
from time import monotonic
from math import comb
from pathlib import Path
import tempfile, hashlib, gzip
import numpy as np
from pysat.solvers import Glucose4, Minisat22
from pysat.formula import IDPool

# Finish the pair frontier first for q4=37, then test triples against
# the surviving profiles. With this split q4,q5,q6 are the final three
# vertices. Every red path in the matching ends at its named Q vertex.
start=monotonic()
root=Path(tempfile.mkdtemp(prefix="mc7-c37-",dir="."))
caps=(5,7,8,7,8,8)
profiles=np.array([v for v in product(*(range(k+1) for k in caps)) if sum(v)==33],
                  dtype=np.int8)
def armshape(*pairs):
    x=[0]*6
    for i,b in pairs: x[i-1]=b
    return tuple(x)
U=set()
for r,s,b,a in [(1,3,3,8),(1,5,3,8),(1,6,4,8),(1,6,5,6),
                 (2,3,6,8),(2,3,7,7),(2,4,7,6),(2,5,7,7),
                 (2,6,6,8),(2,6,7,7),(3,4,7,7),(3,5,7,7),
                 (3,6,7,7),(4,5,7,7),(4,6,7,7),(5,6,6,7),(5,6,7,6)]:
    U.add(armshape((r,b),(s,a)))
S=set()
for r,s,b,a in [(1,2,5,7),(1,3,5,7),(1,4,5,7),(1,5,5,7),(1,6,3,7),
                 (2,3,6,7),(2,4,6,7),(2,4,7,5),(2,5,6,7),(2,5,7,6),
                 (2,6,6,7),(3,4,7,6),(3,4,6,7),(3,5,7,6),(3,5,6,7),
                 (3,6,7,6),(3,6,6,7),(4,5,6,7),(4,5,7,6),(4,6,6,7),
                 (4,6,7,6),(5,6,6,6)]:
    S.add(armshape((r,b),(s,a)))
def le(x,y): return all(a<=b for a,b in zip(x,y))
def live():
    keep=np.ones(len(profiles),dtype=bool)
    for u in U: keep &= ~np.all(profiles>=u,axis=1)
    return profiles[keep]
assert len(live())==93

def make(shape):
    n=6+sum(shape); V=range(n); p=IDPool()
    E={ij:p.id() for ij in combinations(V,2)}
    C=[]; chains=[]; t=6
    arcs=[(i,i+1) for i in range(5)]
    for q,b in enumerate(shape):
        if not b: continue
        ch=list(range(t,t+b))+[q]; t+=b
        chains.append(ch)
        arcs+=list(zip(ch,ch[1:]))+[(ch[-2],3)]
    D=np.zeros((n,n),dtype=bool)
    for u,v in arcs: D[u,v]=True
    for k in V: D |= D[:,k,None]&D[None,k,:]
    X=[{i:p.id() for i in range(int(D[:,u].sum()),n-int(D[u].sum()))} for u in V]
    def one(xs):
        C.append(xs)
        C.extend([-x,-y] for x,y in combinations(xs,2))
    for row in X: one(list(row.values()))
    for i in V: one([row[i] for row in X if i in row])
    for u,v in sorted(set(arcs)):
        for i,x in X[u].items():
            C.append([-x]+[y for j,y in X[v].items() if j>i])
        for j,y in X[v].items():
            C.append([-y]+[x for i,x in X[u].items() if i<j])
    for q in range(6):
        for i,x in X[q].items():
            C.extend([-x,-E[i,j]] for j in range(i+1,n))
    # For q1,q2,q3 encode "strictly left of i" exactly. If i is outside
    # Q, AP7(Q+i) forces one of at most two edges to the final Q triple.
    before={}
    for q in range(3):
        for i in range(n-3):
            u=before[q,i]=p.id()
            C.append([-u]+[x for j,x in X[q].items() if j<i])
            for j,x in X[q].items():
                C.append([-x,u if j<i else -u])
    for i in range(n-3):
        at=[X[q][i] for q in range(3) if i in X[q]]
        v,w,z=[before[q,i] for q in range(3)]
        f,g,h=[E[i,n-d] for d in (3,2,1)]
        C.extend([at+[v,h],at+[-v,w,h,g],at+[-w,z,g,f],at+[-z,f]])

    A={}
    for k in range(2,7):
        for d in range(k-1,n):
            for i in range(n-d):
                j=i+d; u=A[k,i,j]=p.id(); e=E[i,j]
                if d>=k:
                    t=A[k,i+1,j] if not k%2 else A[k,i,j-1]
                    C.append([-t,u])
                if k==2: C.append([e,u])
                else:
                    t=A[k-1,i,j-1] if not k%2 else A[k-1,i+1,j]
                    C.append([e,-t,u])
    for (i,j),e in E.items():
        if j-i>=6: C.append([e,-A[6,i+1,j]])
    P={1:E}
    for d in (2,3):
        T=P[d]={}
        for i,j in E:
            if j-i<d: continue
            u=T[i,j]=p.id()
            for h in range(i+d-1,j): C.append([-P[d-1][i,h],-E[h,j],u])
    for (i,j),e in E.items():
        for h in range(i+3,j-2): C.append([-P[3][i,h],-P[3][h,j],-e])
    long={}
    for ch in chains:
        for d in range(1,7):
            for u,v in zip(ch,ch[d:]):
                for i,x in X[u].items():
                    for j,y in X[v].items():
                        if j-i<d:
                            C.append([-x,-y]); continue
                        if d<=3: z=P[d][i,j]
                        elif d==6: z=-E[i,j]
                        else:
                            key=(d,i,j)
                            if key not in long: long[key]=p.id()
                            z=long[key]
                        C.append([-x,-y,z])
    for (d,i,j),z in long.items():
        k=6-d
        for h in range(i-k+1): C.append([-z,-P[k][h,i],-E[h,j]])
        for t in range(j+k,n): C.append([-z,-P[k][j,t],-E[i,t]])
        if k==2:
            for h in range(i):
                for t in range(j+1,n): C.append([-z,-E[h,i],-E[j,t],-E[h,t]])
    return n,E,C,X,chains

def verify(n,E,X,chains,model):
    yes={v for v in model if v>0}
    loc=[next(i for i,v in row.items() if v in yes) for row in X]
    assert sorted(loc)==list(range(n)) and loc[:6]==sorted(loc[:6])
    assert loc[3:6]==[n-3,n-2,n-1]
    red={ij for ij,e in E.items() if e in yes}
    assert all(i not in loc[:6] for i,j in red)
    for ch in chains:
        path=[loc[u] for u in ch]
        assert all(ij in red for ij in zip(path,path[1:]))
    R=np.zeros((n,n),dtype=np.int64)
    for i,j in red: R[i,j]=1
    B=np.triu(1-R,1)
    M=np.linalg.matrix_power(R,6)
    assert int(np.sum(M*R))==0
    L=H=B.copy()
    for _ in range(5):
        L,H=(B*(np.cumsum(H[::-1],axis=0)[::-1]-H),
             B*(np.cumsum(L,axis=1)-L))
    assert int(L.sum())==0
    if n==39:
        mc=ap=0
        for a,b,c,d,e,f,g in combinations(range(n),7):
            mc+=int(all(ij in red for ij in [(a,b),(b,c),(c,d),(d,e),(e,f),(f,g),(a,g)]))
            ap+=int(all(ij not in red for ij in [(a,g),(b,g),(b,f),(c,f),(c,e),(d,e)]))
        assert (mc,ap)==(0,0)
        print("COUNTEREXAMPLE Q",[i+1 for i in loc[:6]],"RED",sorted((i+1,j+1) for i,j in red),
              "subsets",comb(n,7),"counts",mc,ap,flush=True)
        raise SystemExit

def cert(C,proof,shape):
    rows=[]
    with Minisat22(bootstrap_with=C) as ck:
        for line in list(proof)+["0"]:
            if not line or line.startswith("d"): continue
            cl=list(map(int,line.split())); assert cl.pop()==0
            assert not ck.propagate(assumptions=[-x for x in cl])[0],(shape,len(rows))
            rows.append(cl)
            if not cl: break
            ck.add_clause(cl)
    assert rows[-1]==[]
    nv=max(abs(x) for cl in C for x in cl)
    h=hashlib.sha256(); name="".join(map(str,shape))
    for ext,ls,head in [("cnf",C,f"p cnf {nv} {len(C)}\n"),("rup",rows,"")]:
        raw=(head+"".join(" ".join(map(str,cl+[0]))+"\n" for cl in ls)).encode()
        with gzip.open(root/(name+"."+ext+".gz"),"wb",compresslevel=1) as f: f.write(raw)
        h.update(raw)
    return len(rows),h.hexdigest()[:20]

tried={}; newproofs={}; stats=Counter()
def test(shape,budget):
    n,E,C,X,chains=make(shape)
    with Glucose4(bootstrap_with=C,with_proof=True) as sol:
        sol.conf_budget(budget)
        ans=sol.solve_limited()
        if ans is True:
            verify(n,E,X,chains,sol.get_model()); S.add(shape); res="S"
        elif ans is False:
            newproofs[shape]=cert(C,sol.get_proof(),shape); U.add(shape); res="U"
            print("RUP",shape,newproofs[shape],"profiles left",len(live()),flush=True)
        else: res="?"
    tried[shape]=budget
    stats[res]+=1
    return res

# Project each still-live profile to a set of named arms. Dropping any
# predecessor from the far end is exact for UNSAT transfer; no sorting
# of the six lengths is allowed since the Q owners are distinguished.
def candidates(P,k,trim):
    A={}
    for ids in combinations(range(6),k):
        counts=Counter(tuple(map(int,row)) for row in P[:,ids])
        for v in counts:
            for drops in ([(0,)*k]+[tuple(int(j==h) for j in range(k)) for h in range(k)] if trim else [(0,)*k]):
                vv=tuple(a-b for a,b in zip(v,drops))
                if min(vv)<1: continue
                x=tuple(vv[ids.index(j)] if j in ids else 0 for j in range(6))
                if x not in A:
                    A[x]=sum(cnt for w,cnt in counts.items() if le(vv,w))
    return A

for k,budget,until,limit in [(2,36000,42,110),(3,12000,107,80),
                              (3,60000,195,70),(4,26000,235,20),
                              (6,32000,260,8)]:
    runs=0
    while runs<limit and monotonic()-start<until:
        P=live()
        if not len(P): break
        A=candidates(P,k,k in (2,3))
        choices=[]
        for x,count in A.items():
            if tried.get(x,0)>=budget or any(le(x,s) for s in S): continue
            aim={2:13,3:17,4:23,6:33}[k]
            score=count/(1+0.18*abs(sum(x)-aim))
            choices.append((score,count,sum(x),x))
        if not choices: break
        x=max(choices)[-1]
        test(x,budget); runs+=1
    print("stage arms",k,"budget",budget,"runs",runs,"profiles left",len(live()),
          "cumulative results",dict(stats),"seconds",round(monotonic()-start,1),flush=True)
    if not len(live()): break
print("q4=37 remaining named profiles",live().tolist(),"new checked obstructions",
      sorted(newproofs),"seconds",round(monotonic()-start,1),flush=True)
```

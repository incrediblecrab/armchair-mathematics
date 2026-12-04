```python
from itertools import combinations, product
from time import monotonic
from math import comb
from pathlib import Path
import tempfile, gzip, hashlib
import numpy as np
from pysat.solvers import Glucose4, Minisat22
from pysat.formula import IDPool

start=monotonic()
root=Path(tempfile.mkdtemp(prefix="mc7-armpairs-",dir="."))
# Each shape keeps all six Q and two specified arms. Reverse the vertex
# order for successor arms so both arms end at their named owners. In
# that orientation the forbidden blue path is reversed too.
def instance(side,r,b,s,a):
    lens={r:b,s:a}
    marker=4 if side=="L" else 3
    n=6+b+a
    p=IDPool()
    C=[]
    V=range(n)
    E={ij:p.id() for ij in combinations(V,2)}
    Q=list(range(6))
    chains={}
    labels=6
    for rank,length in lens.items():
        chain=list(range(labels,labels+length))+[rank-1]
        labels+=length
        chains[rank]=chain
    arcs=[(i,i+1) for i in range(5)]
    for chain in chains.values():
        arcs.extend(zip(chain,chain[1:]))
        if len(chain)>1: arcs.append((chain[-2],marker-1))
    D=np.zeros((n,n),dtype=bool)
    for i,j in arcs: D[i,j]=True
    for k in range(n): D |= D[:,k,None]&D[None,k,:]
    assert not D.diagonal().any()
    X=[{i:p.id() for i in range(int(D[:,u].sum()),n-int(D[u].sum()))} for u in V]
    def one(xs):
        C.append(xs)
        C.extend([-v,-w] for v,w in combinations(xs,2))
    for row in X: one(list(row.values()))
    for i in V: one([x[i] for x in X if i in x])
    for u,v in set(arcs):
        for i,x in X[u].items():
            C.append([-x]+[y for j,y in X[v].items() if i<j])
        for j,y in X[v].items():
            C.append([-y]+[x for i,x in X[u].items() if i<j])
    for u in Q:
        for i,x in X[u].items():
            for j in range(i+1,n): C.append([-x,-E[i,j]])
    # Full paper-defined avoidance on the reduced ordered graph.
    A={}
    def ae(i,j):
        return E[i,j] if side=="L" else E[n-1-j,n-1-i]
    for k in range(2,7):
        for d in range(k-1,n):
            for i in range(n-d):
                j=i+d
                u=A[k,i,j]=p.id()
                if d>=k:
                    t=A[k,i+1,j] if k%2==0 else A[k,i,j-1]
                    C.append([-t,u])
                if k==2: C.append([ae(i,j),u])
                else:
                    t=A[k-1,i,j-1] if k%2==0 else A[k-1,i+1,j]
                    C.append([ae(i,j),-t,u])
    for i,j in E:
        if j-i>=6: C.append([ae(i,j),-A[6,i+1,j]])
    P={1:E}
    for d in (2,3):
        T=P[d]={}
        for i,j in E:
            if j-i<d: continue
            u=T[i,j]=p.id()
            for h in range(i+d-1,j): C.append([-P[d-1][i,h],-E[h,j],u])
    for (i,j),e in E.items():
        for h in range(i+3,j-2): C.append([-P[3][i,h],-P[3][h,j],-e])
    # Channel known segments directly to the positional path variables,
    # including the blue closing edge of every six-edge segment.
    long={}
    for chain in chains.values():
        for d in (1,2,3,4,5,6):
            for u,v in zip(chain,chain[d:]):
                for i,x in X[u].items():
                    for j,y in X[v].items():
                        if j-i<d:
                            C.append([-x,-y])
                            continue
                        if d<=3: z=P[d][i,j]
                        elif d==6: z=-E[i,j]
                        else:
                            key=(d,i,j)
                            if key not in long: long[key]=p.id()
                            z=long[key]
                        C.append([-x,-y,z])
    for (d,i,j),z in long.items():
        k=6-d
        for h in range(i-k+1):
            C.append([-z,-P[k][h,i],-E[h,j]])
        for h in range(j+k,n):
            C.append([-z,-P[k][j,h],-E[i,h]])
        if k==2:
            for h in range(i):
                for t in range(j+1,n):
                    C.append([-z,-E[h,i],-E[j,t],-E[h,t]])
    return n,E,C,X,chains

def verify(n,E,X,chains,side,model):
    yes={v for v in model if v>0}
    loc=[next(i for i,v in row.items() if v in yes) for row in X]
    assert sorted(loc)==list(range(n)) and loc[:6]==sorted(loc[:6])
    red={ij for ij,e in E.items() if e in yes}
    assert all(i not in loc[:6] for i,j in red)
    for ch in chains.values():
        path=[loc[u] for u in ch]
        assert all(ij in red for ij in zip(path,path[1:]))
        assert all(i<loc[(4 if side=="L" else 3)-1] for i in path[:-1])
    if side=="R": red={(n-1-j,n-1-i) for i,j in red}
    R=[bytearray(n) for _ in range(n)]
    for i,j in red: R[i][j]=1
    for a,b,c,d,e,f,g in combinations(range(n),7):
        assert not(R[a][b] and R[b][c] and R[c][d] and R[d][e] and R[e][f] and R[f][g] and R[a][g])
        assert R[a][g] or R[b][g] or R[b][f] or R[c][f] or R[c][e] or R[d][e]

def check(C,proof,tag):
    rows=[]
    with Minisat22(bootstrap_with=C) as ck:
        for line in list(proof)+["0"]:
            if not line or line.startswith("d"): continue
            cl=list(map(int,line.split()))
            assert cl.pop()==0
            assert not ck.propagate(assumptions=[-x for x in cl])[0],(tag,len(rows))
            rows.append(cl)
            if not cl: break
            ck.add_clause(cl)
    assert rows[-1]==[]
    nv=max(abs(x) for cl in C for x in cl)
    h=hashlib.sha256()
    for ext,ls,head in [("cnf",C,f"p cnf {nv} {len(C)}\n"),("rup",rows,"")]:
        data=(head+"".join(" ".join(map(str,cl+[0]))+"\n" for cl in ls)).encode()
        with gzip.open(root/(tag+"."+ext+".gz"),"wb",compresslevel=1) as f: f.write(data)
        h.update(data)
    return len(rows),h.hexdigest()[:16]

def test(side,r,b,s,a,budget):
    n,E,C,X,chains=instance(side,r,b,s,a)
    with Glucose4(bootstrap_with=C,with_proof=True) as sol:
        sol.conf_budget(budget)
        ans=sol.solve_limited()
        if ans is None: return "?"
        if ans:
            verify(n,E,X,chains,side,sol.get_model())
            return "S"
        st,sha=check(C,sol.get_proof(),f"{side}{r}-{b}_{s}-{a}")
        print("RUP",side,"named arms",r,b,s,a,"steps",st,sha,flush=True)
        return "U"

# Search first for short *hereditary* obstructions covering many entire
# six-path profiles. For reversed successor arms the printed owner rank
# r is q_(7-r) in the original order. Single-arm caps are from turn 7.
for side,caps,seconds in [("L",[5,7,8,7,8,8],118),("R",[8]*6,128)]:
    until=monotonic()+seconds
    profiles=np.array([v for v in product(*(range(k+1) for k in caps)) if sum(v)==33],
                      dtype=np.int8)
    live=np.ones(len(profiles),dtype=bool)
    U=set(); S=set(); tried=set()
    pairs=list(combinations(range(6),2))
    for roundno in range(4):
        if monotonic()>until: break
        for r,s in pairs:
            if monotonic()>until or not live.any(): break
            # Recompute after each checked exclusion. Prefer a threshold
            # near 13 combined predecessors, where two paths start to bind.
            L=profiles[live]
            choices=[]
            for b in range(2,caps[r]+1):
                for a in range(2,caps[s]+1):
                    if (r,s,b,a) in tried: continue
                    if any(i==r and j==s and x<=b and y<=a for i,j,x,y in U): continue
                    if any(i==r and j==s and x>=b and y>=a for i,j,x,y in S): continue
                    count=int(np.sum((L[:,r]>=b)&(L[:,s]>=a)))
                    if count:
                        score=count/(1+abs(b+a-(12+min(roundno,2))))**3
                        choices.append((score,count,b,a))
            if not choices: continue
            _,count,b,a=max(choices)
            tried.add((r,s,b,a))
            result=test(side,r+1,b,s+1,a,12000 if roundno<2 else 26000)
            if result=="U":
                U.add((r,s,b,a))
                live &= ~((profiles[:,r]>=b)&(profiles[:,s]>=a))
            if result=="S": S.add((r,s,b,a))
            print("pair",side,r+1,s+1,"arms",b,a,result,"still live",
                  int(live.sum()),"/",len(live),flush=True)
    print("summary",side,"checked pair obstructions",sorted(U),
          "initial/end profiles",len(profiles),int(live.sum()),
          "elapsed",round(monotonic()-start,1),flush=True)
```

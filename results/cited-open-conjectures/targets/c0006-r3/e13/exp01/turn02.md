```python
from itertools import combinations_with_replacement, combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
import random

def blue(a,b):
    return (a-b)%8 in (0,1,2,6,7)

def profiles(q):
    B=5*q//2
    if q==16:
        return [((1,)*8,(5,)*8)]
    out=[]
    for h in combinations_with_replacement(range(8),q//2):
        s=tuple(h.count(i) for i in range(8))
        if max(s)==len(h) or s!=min(tuple(s[(a+d*i)%8] for i in range(8))
                                    for a in range(8) for d in (-1,1)):
            continue
        x=tuple(3*q-B-s[i]-s[(i+3)%8]-s[(i+6)%8] for i in range(8))
        m=sum(x[i]*(x[i]-1)//2 for i in range(8))+sum(
            x[i]*x[j] for i in range(8) for j in range(i) if blue(i,j))
        if m<=sum(B-h for h in range(1,q)):
            out.append((s,x))
    def key(z):
        s=z[0]
        return (sum(v*v for v in s),max(abs(8*sum(s[(i+j)%8] for j in range(k))-k*sum(s))
                                          for i in range(8) for k in range(1,8)),s)
    return sorted(out,key=key)

def dp(w):
    n=len(w)
    L=[[1]*n for _ in w]; R=[[1]*n for _ in w]
    for i in reversed(range(n)):
        for j in range(i+1,n):
            L[i][j]=L[i][j-1]; R[i][j]=R[i+1][j]
            if blue(w[i],w[j]):
                L[i][j]=max(L[i][j],1+R[i+1][j])
                R[i][j]=max(R[i][j],1+L[i][j-1])
    i=max(range(n),key=lambda i:L[i][-1])
    j=n-1; left=True; path=[]; score=L[i][j]
    while i<j:
        if left:
            if L[i][j]==L[i][j-1]:
                j-=1; continue
            path.append(i); i+=1
        else:
            if R[i][j]==R[i+1][j]:
                i+=1; continue
            path.append(j); j-=1
        left=not left
    path.append(i)
    assert len(path)==score and all(blue(w[a],w[b]) for a,b in zip(path,path[1:]))
    return score,path

def search(q,x,seconds):
    start=monotonic(); deadline=start+seconds
    t=[i for i in range(8) for _ in range(x[i])]; n=len(t)
    ids=[[u for u in range(n) if t[u]==i] for i in range(8)]
    O=[[0]*n for _ in t]; serial=0
    for u,v in combinations(range(n),2):
        serial+=1; O[u][v]=serial; O[v][u]=-serial
    solver=Solver(name="g4"); add=solver.add_clause
    for u,v,z in combinations(range(n),3):
        add([-O[u][v],-O[v][z],O[u][z]])
        add([O[u][v],O[v][z],-O[u][z]])
    for group in ids:
        for u,v in zip(group,group[1:]): add([O[u][v]])
    if len(set(x))==1:
        for group in ids[1:]: add([O[0][group[0]]])
        add([O[ids[1][0]][ids[7][0]]])
    cliques=[set((i,(i+1)%8,(i+2)%8)) for i in range(8)]
    seen=set(); models=0; best=n+1; bestword=None
    def block(pairs):
        c=tuple(sorted(set(-O[u][v] for u,v in pairs if t[u]!=t[v])))
        if c not in seen:
            seen.add(c); add(list(c))
    while monotonic()<deadline:
        solver.conf_budget(3000)
        sat=solver.solve_limited()
        if sat is None: continue
        if not sat:
            result="UNSAT"; break
        model=solver.get_model(); models+=1
        order=sorted(range(n),key=lambda u:sum(model[abs(O[v][u])-1]==O[v][u]
                                                for v in range(n) if u!=v))
        w=[t[u] for u in order]
        score,p=dp(w)
        if score<best:
            best=score; bestword=''.join(map(str,w))
        if score<=q:
            assert len(w)==(5*q+1)//2 and Counter(w)==Counter(t)
            assert all(blue(a,b) or blue(a,c) or blue(b,c) for a,b,c in combinations(w,3))
            result="HIT";break
        # Always block the ordered copy found by the exact interval DP.
        p=sorted(p[:q+1])
        block([(order[u],order[v]) for u,v in zip(p,p[1:])])
        # A short outside-in path followed by an unordered inner clique
        # gives a much less restrictive obstruction than a full chain.
        before=len(seen)
        def walk(lo,hi,T,last,path,depth):
            need=q+1-depth
            for C in cliques:
                usable=[i for i in range(lo+1,hi) if w[i] in C and blue(last,w[i])]
                if len(usable)<need: continue
                ext=sorted(path)
                base=[(order[u],order[v]) for u,v in zip(ext,ext[1:])]
                for offset in range(len(usable)-need+1):
                    chosen=usable[offset:offset+need]
                    pairs=base[:]
                    for a in C:
                        local=[v for v in chosen if w[v]==a]
                        if local:
                            if lo>=0: pairs.append((order[lo],order[local[0]]))
                            if hi<n: pairs.append((order[local[-1]],order[hi]))
                    block(pairs)
                return
            if depth>=min(6,q-1) or len(seen)-before>=500: return
            used=set()
            for v in (range(lo+1,hi) if T else range(hi-1,lo,-1)):
                a=w[v]
                if a in used or not blue(last,a): continue
                used.add(a)
                walk(v if T else lo,hi if T else v,not T,a,path+[v],depth+1)
        for group in ids:
            if group:
                v=order.index(group[0])
                walk(v,n,False,w[v],[v],1)
    else:
        result="TIMEOUT"
    solver.delete()
    return result,models,len(seen),best,bestword

jobs=[(6,0,15),(16,0,33)]
jobs += [(8,i,15) for i in range(4)]
jobs += [(10,i,12) for i in range(5)]
jobs += [(12,i,12) for i in range(5)]
for q,i,budget in jobs:
    s,x=profiles(q)[i]
    r=search(q,x,budget)
    print(q,i,"s="+''.join(map(str,s)),"x="+''.join(map(str,x)),*r,flush=True)
    if r[0]=="HIT":break
```

```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Minisat22
import time, shutil, json

start=time.monotonic()
print("Available native tools:",{s:shutil.which(s) for s in ("plantri","g++","drat-trim")},flush=True)
K4=((1,2,3),(0,3,2),(0,1,3),(0,2,1))
counts={4:1,5:1,6:2,7:5,8:14,9:50,10:233,11:1249,12:7595}

def canon(R,root=None):
    d=tuple(map(len,R)); n=len(R); md=min(d)
    us=[root] if root is not None else [u for u in range(n) if d[u]==md]
    mv=min(d[v] for u in us for v in R[u])
    best=None
    for u in us:
        for v in R[u]:
            if d[v]!=mv: continue
            for sign in (1,-1):
                ids=[-1]*n; ids[u]=0; todo=[(u,v)]; out=[]
                for x,p in todo:
                    row=R[x]; j=row.index(p); rr=row[j:]+row[:j]
                    if sign<0: rr=rr[:1]+rr[:0:-1]
                    out.append(len(rr))
                    for y in rr:
                        if ids[y]<0: ids[y]=len(todo); todo.append((y,x))
                        out.append(ids[y])
                k=bytes(out)
                if best is None or k<best: best=k
    return best

def grow(S):
    out={}
    for R in S:
        w=len(R)
        for u,r in enumerate(R):
            for i,j in combinations(range(len(r)),2):
                a,b=r[i],r[j]; T=list(R)
                T[u]=(a,w,b)+r[j+1:]+r[:i]; T.append(r[i:j+1]+(u,))
                for x in r[i+1:j]: T[x]=tuple(w if y==u else y for y in R[x])
                k=R[a].index(u); T[a]=R[a][:k]+(w,)+R[a][k:]
                k=R[b].index(u)+1; T[b]=R[b][:k]+(w,)+R[b][k:]
                T=tuple(T)
                if min(len(T[u]),len(T[w]))!=min(map(len,T)): continue
                out.setdefault(canon(T),T)
    return list(out.values())

def faces_seps(R):
    m=len(R); F=set(); shores=[]
    for u,row in enumerate(R):
        assert len(row)==len(set(row)) and u not in row
        for i,v in enumerate(row):
            w=row[(i+1)%len(row)]
            assert R[v][(R[v].index(w)+1)%len(R[v])]==u
            F.add(tuple(sorted((u,v,w))))
    assert len(F)==2*m-4
    for u,row in enumerate(R):
        for v,w in combinations(sorted(y for y in row if y>u),2):
            t=(u,v,w)
            if w not in R[v] or t in F: continue
            tri=set(t); left=set(range(m))-tri; q=[min(left)]; left.remove(q[0])
            for z in q:
                for y in R[z]:
                    if y in left: left.remove(y); q.append(y)
            assert left
            shores.append(tuple(sum(1<<y for y in side) for side in (tri,q,left)))
    return sorted(F),shores

def branching(shores,x):
    bit=1<<x
    parts=[]
    for t,a,b in shores:
        if bit&t: continue
        if b&bit: a,b=b,a
        if a!=bit: parts.append(b)
    parts.sort(key=int.bit_count)
    deg=[1]*len(parts)+[0]
    for i,p in enumerate(parts):
        parent=next((j for j in range(i+1,len(parts)) if p&parts[j]==p),len(parts))
        deg[parent]+=1
    return max(deg)>=3

def disks(R):
    fs,seps=faces_seps(R); seen=set()
    for x in range(len(R)):
        k=canon(R,x)
        if k in seen: continue
        seen.add(k)
        lab=lambda y:y-int(y>x)
        D=tuple(tuple(lab(w) for w in row if w!=x) for u,row in enumerate(R) if u!=x)
        F=tuple(tuple(map(lab,t)) for t in fs if x not in t)
        o=tuple(map(lab,R[x]))
        assert len(F)==2*len(D)-2-len(o)
        adj=sum(len(D[u])==len(D[o[i-1]])==3 for i,u in enumerate(o))
        yield D,F,o,adj,branching(seps,x)

def check_expanded(D,F,M,c):
    G=[list(row) for row in D]; colors=c[:]
    for i in M:
        t=F[i]; s={c[w] for w in t}
        assert len(s)==3
        g=len(G); G.append(list(t)); colors.append(6-sum(s))
        for w in t: G[w].append(g)
    assert all(len({colors[w] for w in row})>=min(3,len(row)) for row in G)

def cover(D,F,o):
    n=len(D); h=len(F); C=[]; A=[]
    X=lambda v,k:4*v+k+1
    P=[4*n+v+1 for v in range(n)]
    Q=[5*n+i+1 for i in range(h)]
    U=[h+v+1 for v in range(n)]
    for v,row in enumerate(D):
        C.append([X(v,k) for k in range(4)])
        C.extend([-X(v,k),-X(v,l)] for k,l in combinations(range(4),2))
        for s in combinations(range(4),min(3,len(row))-1):
            C.append([-P[v]]+[X(w,k) for w in row for k in range(4) if k not in s])
        ii=[i+1 for i,t in enumerate(F) if v in t]
        A.append([U[v]]+ii); A.extend([-U[v],-i] for i in ii)
    for i,t in enumerate(F):
        for v,w in combinations(t,2):
            C.extend([-Q[i],-X(v,k),-X(w,k)] for k in range(4))
    steps=0
    with Minisat22(bootstrap_with=C) as col, Minisat22(bootstrap_with=A) as mark:
        col.set_phases(P+Q); mark.set_phases(U+[-i-1 for i in range(h)])
        while mark.solve():
            mm=set(mark.get_model())
            M=[i for i in range(h) if i+1 in mm]
            cp=[p for p,u in zip(P,U) if u in mm]; cq=[Q[i] for i in M]
            tries=([P+Q] if not steps else [])+[cp+Q,P+cq,cp+cq]
            done=set()
            for a in tries:
                k=tuple(a)
                if k not in done and col.solve(assumptions=a): break
                done.add(k)
            else:
                print("CANDIDATE",json.dumps(dict(rotation=D,outer=o,faces=F,marks=M)),flush=True)
                raise SystemExit
            model=set(col.get_model())
            c=[next(k for k in range(4) if X(v,k) in model) for v in range(n)]
            check_expanded(D,F,M,c)
            block=[U[v] for v,row in enumerate(D) if len({c[w] for w in row})<min(3,len(row))]
            block += [i+1 for i,t in enumerate(F) if len({c[w] for w in t})<3]
            assert all(lit not in mm for lit in block)
            mark.add_clause(block); steps+=1
    return steps

S=[K4]
print("core 2:",cover(((1,),(0,)),(),(0,1)),"witness, 1 marking",flush=True)
for n in range(3,12):
    assert len(S)==counts[n+1]
    hist=Counter(); cat=Counter(); masks=0; best=None; best_both=None
    for j,R in enumerate(S):
        if time.monotonic()-start>272:
            print("PARTIAL core",n,"spheres",j,"disks",sum(hist.values()),"markings",masks,flush=True)
            raise SystemExit
        for D,F,o,a,b in disks(R):
            s=cover(D,F,o); hist[s]+=1; masks+=1<<len(F)
            cat[(bool(a),b,s==1)]+=1
            if best is None or s>best[0]: best=(s,D,o,F)
            if a and b and (best_both is None or s>best_both[0]): best_both=(s,D,o,F)
    print("COMPLETE core",n,"spheres",len(S),"disks",sum(hist.values()),"markings",masks,
          "universal",hist[1],"witnesses",sum(k*v for k,v in hist.items()),
          "max",max(hist),"seconds",round(time.monotonic()-start,2),flush=True)
    if n==11:
        print("core 11 categories (adjacent boundary 3s, branching separator tree, universal):",
              sorted(cat.items()),"\ncover counts:",sorted(hist.items()),
              "\nmost witnesses in both-priorities subset:",best_both,flush=True)
    else:
        S=grow(S)
```

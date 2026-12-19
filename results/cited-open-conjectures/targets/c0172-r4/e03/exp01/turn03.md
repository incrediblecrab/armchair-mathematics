```python
from collections import Counter
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver
import shutil

start = monotonic()
print("plantri:", shutil.which("plantri"), "compiler:", shutil.which("g++"), flush=True)

def rotations(F):
    s = [{} for _ in range(1+max(map(max,F)))]
    for a,b,c in F:
        s[a][b]=c
        s[b][c]=a
        s[c][a]=b
    R=[]
    for t in s:
        w=next(iter(t))
        q=[w]
        while t[q[-1]]!=w:
            q.append(t[q[-1]])
        assert len(q)==len(t)
        R.append(q)
    return R

def canon(R,root=None):
    D=list(map(len,R))
    if root is None:
        h=Counter(D)
        d=min(h,key=lambda k:(h[k],k))
        A=[v for v in range(len(R)) if D[v]==d]
    else:
        A=[root]
    flags=[(D[b],D[q[(j+e)%len(q)]],a,j,e)
           for a in A for q in (R[a],) for j,b in enumerate(q) for e in (1,-1)]
    pre=min(flags)[:2]
    best=None
    for db,dc,a,j,e in flags:
        if (db,dc)!=pre: continue
        order=[a]
        parent=[R[a][j]]
        ids={a:0}
        code=bytearray()
        for i,v in enumerate(order):
            q=R[v]
            b=q.index(parent[i])
            code.append(len(q))
            for z in range(len(q)):
                w=q[(b+e*z)%len(q)]
                if w not in ids:
                    ids[w]=len(order)
                    order.append(w)
                    parent.append(v)
                code.append(ids[w])
        if best is None or code<best: best=code
    return bytes(best)

def grow(P):
    seen={}
    for F in P:
        R=rotations(F)
        n=len(R)
        for i,(a,b,c) in enumerate(F):
            T=F[:i]+F[i+1:]+((a,b,n),(b,c,n),(c,a,n))
            seen.setdefault(canon(rotations(T)),T)
        for v,q in enumerate(R):
            d=len(q)
            for s in range(3,min(4,d)+1):
                comp=d+2-s
                if comp<s: continue
                for j in range(d):
                    p=(q+q)[j:j+s]
                    if comp==s and p[0]>p[-1]: continue
                    rm={frozenset((v,x,y)) for x,y in zip(p,p[1:])}
                    T=tuple(f for f in F if frozenset(f) not in rm)
                    T+=tuple((n,x,y) for x,y in zip(p,p[1:]))+((v,p[0],n),(v,n,p[-1]))
                    seen.setdefault(canon(rotations(T)),T)
    return list(seen.values())

def disks(F):
    R=rotations(F)
    n=len(R)
    Q=list(map(set,R))
    sep=sum(len(Q[a]&Q[b])-2 for a in range(n) for b in Q[a] if a<b)//3
    keys=set()
    for a,q in enumerate(R):
        if not 4<=len(q)<n-1: continue
        k=canon(R,a)
        if k in keys: continue
        keys.add(k)
        yield (tuple(v-(v>a) for v in q),
               tuple(tuple(v-(v>a) for v in f) for f in F if a not in f),sep)

pairs=list(combinations(range(4),2))
def cover(B,F):
    n=1+max(map(max,F))
    m=len(F)
    N=[set() for _ in range(n)]
    I=[[] for _ in range(n)]
    for i,f in enumerate(F,1):
        for v in f:
            I[v].append(i)
            N[v].update(w for w in f if w!=v)
    assert sum(map(len,N))==2*(3*n-3-len(B)) and m==2*n-2-len(B)
    X=[[1+4*v+c for c in range(4)] for v in range(n)]
    R=[4*n+1+i for i in range(m)]
    G=[4*n+m+1+v for v in range(n)]
    U=[m+1+v for v in range(n)]
    innercnf=[[X[0][0]]]
    outercnf=[]
    for v in range(n):
        innercnf.append(X[v])
        innercnf.extend([ -X[v][a],-X[v][b]] for a,b in pairs)
        for S in combinations(range(4),min(3,len(N[v]))-1):
            innercnf.append([-G[v]]+[X[w][c] for c in range(4) if c not in S for w in N[v]])
        outercnf.append([U[v]]+I[v])
        outercnf.extend([-U[v],-i] for i in I[v])
    for i,f in enumerate(F):
        for a,b in combinations(f,2):
            innercnf.extend([-R[i],-X[a][c],-X[b][c]] for c in range(4))
    rounds=0
    with Solver(name='g4',bootstrap_with=outercnf) as outer, Solver(name='g4',bootstrap_with=innercnf) as inner:
        while outer.solve():
            O=set(outer.get_model())
            M=[i for i in range(m) if 1+i in O]
            untouched=[v for v in range(n) if U[v] in O]
            sr=[R[i] for i in M]
            sg=[G[v] for v in untouched]
            attempts=([R+G] if rounds==0 else [])+[R+sg,sr+G,sr+sg]
            if not any(inner.solve(assumptions=row) for row in attempts):
                return rounds,M
            pos=set(inner.get_model())
            C=[next(c for c in range(4) if X[v][c] in pos) for v in range(n)]
            fbad=[i+1 for i,f in enumerate(F) if len({C[v] for v in f})<3]
            vbad=[U[v] for v in range(n) if len({C[w] for w in N[v]})<min(3,len(N[v]))]
            clause=fbad+vbad
            assert not O.intersection(clause)
            A=[q.copy() for q in N]
            for i in M:
                S={C[v] for v in F[i]}
                assert len(S)==3
                for v in F[i]: A[v].add(len(C))
                A.append(set(F[i]))
                C.append(6-sum(S))
            assert all(len({C[w] for w in q})>=min(3,len(q)) for q in A)
            outer.add_clause(clause)
            rounds+=1
    return rounds,None

P=[((0,1,2),(1,0,3),(0,2,3),(2,1,3))]
for n,expected in enumerate((1,1,2,5,14,50,233,1249,7595),4):
    if n>4: P=grow(P)
    assert len(P)==expected,(n,len(P))
    print("order",n,"parents",len(P),"generation finished at",round(monotonic()-start,1),flush=True)
    hist=Counter()
    split=Counter()
    hardest=None
    j=0
    for j,F in enumerate(P,1):
        for B,T,sep in disks(F):
            k,M=cover(B,T)
            if M is not None:
                edges=sorted({tuple(sorted(e)) for f in T for e in combinations(f,2)})
                print("CANDIDATE",n,j,"outer",B,"edges",edges,"marks",[T[i] for i in M],flush=True)
                raise SystemExit
            hist[k]+=1
            split[bool(sep),"cores"]+=1
            split[bool(sep),"marks"]+=1<<len(T)
            if hardest is None or k>hardest[0]: hardest=(k,B,T)
        if monotonic()-start>278: break
    print("tested parents",j,"cores",sum(hist.values()),"marks",sum(split[b,"marks"] for b in (True,False)),
          "split",dict(split),"one witness",hist[1],"witness total",sum(k*v for k,v in hist.items()),
          "hardest",hardest,"elapsed",round(monotonic()-start,1),flush=True)
    if j<len(P) or monotonic()-start>240: break
```

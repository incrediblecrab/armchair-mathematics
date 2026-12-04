```python
from itertools import combinations, product
from collections import Counter
import time
import networkx as nx
import numpy as np
from pysat.solvers import Solver

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b

def grow(A,s):
    return tuple(a | (((s>>i)&1)<<len(A)) for i,a in enumerate(A))+(s,)

def comps(A,s):
    while s:
        q = s & -s
        c = 0
        while q:
            b = q & -q
            c |= b
            q = (q-b) | (A[b.bit_length()-1] & s & ~c)
        yield c
        s &= ~c

def paths6(A):
    def go(p,blocked):
        if len(p)==6:
            if p[0]<p[-1]: yield p
            return
        i=p[-1]
        for j in bits(A[i]&~blocked):
            yield from go(p+(j,),blocked|A[i]|(1<<i))
    for i in range(len(A)):
        yield from go((i,),1<<i)

def rowmask(A):
    # Both R+x and R+x+w must be P6-free, where w sees only x.
    n=len(A)
    masks=np.arange(1<<n,dtype=np.int32)
    ok=np.ones(len(masks),dtype=bool)
    for k in (4,5):
        for f in combinations(range(n),k):
            z=sum(1<<i for i in f)
            ds=[(A[i]&z).bit_count() for i in f]
            if max(ds)>2 or sum(ds) not in ((6,) if k==4 else (6,8)): continue
            cs=list(comps(A,z))
            if len(cs)>(1 if k==4 else 2): continue
            ends=[[1<<i for i in bits(c) if (A[i]&c).bit_count()<=1] for c in cs]
            m=masks&z
            for t in product(*ends): ok[m==sum(t)]=False
    return ok

def escape(A,U,k):
    n=len(A)
    cl=[a|1<<i for i,a in enumerate(A)]
    safe=np.array([U&~a for a in cl],dtype=np.int32)
    T=safe if k==1 else safe[:,None]&safe[None,:]
    moves=[list(bits(a)) for a in cl]
    w=max(map(len,moves))
    ix=np.array([m+[m[0]]*(w-len(m)) for m in moves],dtype=np.intp)
    tabs=[]
    for lo in range(0,U.bit_length(),4):
        t=[0]*16
        for s in range(1,16):
            b=s&-s
            i=lo+b.bit_length()-1
            t[s]=t[s-b] | (cl[i]&U if i<n else 0)
        tabs.append(np.array(t,dtype=np.int32))
    while T.all():
        M=np.zeros_like(T)
        for j,t in enumerate(tabs): M|=t[(T>>(4*j))&15]
        M=np.bitwise_and.reduce(M[ix],axis=1)
        if k==2: M=np.bitwise_and.reduce(M.T[ix],axis=1).T
        W=T&M
        if np.array_equal(T,W): return True
        T=W
    return False

def viable(A,d,k):
    U=(1<<len(A))-1
    cap=sum(1<<i for i,a in enumerate(A) if a.bit_count()<d)
    legal=[int(s) for s in np.flatnonzero(rowmask(A)) if s and not (int(s)&~cap)
           and int(s).bit_count()<d]
    return len(legal),[s for s in legal if escape(grow(A,s),U,k)]

skip=(1920,3680,3408,2224,5644,5386,4230,73,6181,6163,55,782,880)
assert not next(paths6(skip),None) and escape(skip,8191,2)
print("Delta=9 skipped-parent Petersen residual: legal rows, live rows",
      viable(skip,9,2),flush=True)

# The remaining unclassified 13-vertex residuals must themselves be minimal
# three-cop cores: a proper connected hard subgraph has order 10, 11 or 12;
# the first two imply Petersen containment, the last gives a hard parent.
# Recurse on a maximum-degree w of such a core. This run covers d>=5,
# where B=R-N[w] has <=7 vertices and cannot split into two hard components.
def graph(A):
    return nx.from_dict_of_lists({i:list(bits(a)) for i,a in enumerate(A)})

def rooted(B,d,deadline):
    k=len(B)
    w=k
    n=k+1+d
    X=range(k+1,n)
    _,S=viable(B,d,1)
    if not S: return [],True,0
    S=set(S)
    G=graph(B)
    aut=nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()
    first=set(S)
    for p in aut:
        first={s for s in first if s<=sum(1<<p[i] for i in bits(s))}
    top=1
    F=[[1]]
    def var():
        nonlocal top
        top+=1
        return top
    def add(*ls):
        if 1 not in ls: F.append([x for x in ls if x!=-1])
    def conj(a,b):
        if -1 in (a,b) or a==-b: return -1
        if a==1: return b
        if b==1 or a==b: return a
        z=var()
        add(-z,a); add(-z,b)
        return z

    E=[[1]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        if j<w: e=1 if B[i]&(1<<j) else -1
        elif w in (i,j): e=1 if i==w else -1
        elif i<w:
            col={(s>>i)&1 for s in (first if j==w+1 else S)}
            e=var() if len(col)==2 else (1 if 1 in col else -1)
        else: e=var()
        E[i][j]=E[j][i]=e
    for i in range(n):
        slots=d-sum(i!=j and e==1 for j,e in enumerate(E[i]))
        if slots<0: return [],True,0
        for part in combinations([e for e in E[i] if e>1],slots+1):
            add(*(-v for v in part))
    for x in X:
        allowed=first if x==w+1 else S
        for s in range(1<<k):
            if s not in allowed:
                add(*(-E[x][i] if s&(1<<i) else E[x][i] for i in range(k)))
    for x,y in combinations(X,2):
        eq=1
        for z in list(reversed(range(k)))+[i for i in X if i not in (x,y)]:
            a,b=E[x][z],E[y][z]
            if a==b: continue
            add(-eq,-a,b)
            nxt=var()
            add(-eq,a,b,nxt); add(-eq,-a,-b,nxt)
            eq=nxt
    for a in range(n):
        for b in range(n):
            if a!=b:
                add(*(conj(E[a][j],-E[b][j]) for j in range(n) if j not in (a,b)))
    if [] in F: return [],True,0

    # Existential certificate, universally closed under moves of both cops.
    T={}; P={}; I={}
    for a in range(n):
        for b in range(a,n):
            ts=[]
            for r in range(n):
                t=-1 if 1 in (E[a][r],E[b][r]) else var()
                T[a,b,r]=T[b,a,r]=t
                P[a,b,r]=P[b,a,r]=var()
                if t!=-1:
                    add(-t,-E[a][r]); add(-t,-E[b][r])
                    ts.append(t)
            add(*ts)
    for a in range(n):
        for b in range(n):
            for r in range(n): I[a,b,r]=var()
    for a in range(n):
        for b in range(n):
            for r in range(n):
                t,u=T[a,b,r],I[a,b,r]
                for j in range(n):
                    if t!=-1 and E[a][j]!=-1: add(-t,-E[a][j],I[j,b,r])
                    if E[b][j]!=-1: add(-u,-E[b][j],P[a,j,r])
                if a<=b:
                    add(-P[a,b,r],*(conj(E[r][j],T[a,b,j]) for j in range(n)))
    ans=[]
    cuts=0
    with Solver(name="cadical195",bootstrap_with=F) as solver:
        while time.monotonic()<deadline:
            solver.conf_budget(3000)
            sat=solver.solve_limited()
            if sat is None: continue
            if not sat: return ans,True,cuts
            model=set(solver.get_model())
            A=tuple(sum(1<<j for j in range(n) if i!=j and E[i][j] in model)
                    for i in range(n))
            bad=list(paths6(A))
            if bad:
                cuts+=len(bad)
                for p in bad:
                    solver.add_clause([(-E[p[i]][p[j]] if j==i+1 else E[p[i]][p[j]])
                                       for i,j in combinations(range(6),2)
                                       if abs(E[p[i]][p[j]])>1])
                continue
            if all(C.bit_count()>=4 and escape(A,C,1) for h in range(n)
                   for C in comps(A,((1<<n)-1)&~(A[h]|1<<h))):
                assert escape(A,(1<<n)-1,2)
                ans.append(A)
            solver.add_clause([(-E[i][j] if E[i][j] in model else E[i][j])
                               for i,j in combinations(range(n),2) if E[i][j]>1])
    return ans,False,cuts

atlas=nx.graph_atlas_g()
stop=time.monotonic()+253
reps=[]
for d in (8,7,6,5):
    k=12-d
    stat=Counter()
    pending=[]
    for idx,g in enumerate(atlas):
        if len(g)!=k or not nx.is_connected(g): continue
        B=tuple(sum(1<<j for j in g[i]) for i in range(k))
        if max(map(int.bit_count,B))>d or next(paths6(B),None) or not escape(B,(1<<k)-1,1):
            continue
        stat["B"]+=1
        if time.monotonic()>=stop:
            pending.append(idx)
            continue
        found,done,cuts=rooted(B,d,min(stop,time.monotonic()+2.8))
        stat["exhausted"]+=int(done)
        stat["P6_cuts"]+=cuts
        stat["allhard_models"]+=len(found)
        if not done: pending.append(idx)
        for A in found:
            G=graph(A)
            if not any(nx.is_isomorphic(G,H) for H in reps):
                reps.append(G)
                print("new core necessary-test survivor",A,"outer viable rows",viable(A,9,2),flush=True)
    print("order 13 inner degree",d,"ledger",dict(stat),"unfinished atlas indices",pending,flush=True)
```

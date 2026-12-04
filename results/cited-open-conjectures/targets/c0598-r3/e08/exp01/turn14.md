```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import time
import networkx as nx
from pysat.solvers import Solver

# Delta=8: a 14-vertex residual missed by the 660-parent census
# need not be induced-minimal. Only assume that no connected one-vertex
# deletion is hard. This still forbids domination between any ordered
# pair of vertices. Do NOT require every component at every guard to be
# hard: mark just one one-roamer-resistant component at a chosen root.
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

def comps(A,s):
    while s:
        q=s&-s
        c=0
        while q:
            b=q&-q
            c|=b
            q=(q-b)|(A[b.bit_length()-1]&s&~c)
        yield c
        s&=~c

def grow(A,s):
    return tuple(a|(((s>>i)&1)<<len(A)) for i,a in enumerate(A))+(s,)

def paths6(A):
    def go(p,block):
        if len(p)==6:
            if p[0]<p[-1]: yield p
            return
        i=p[-1]
        for j in bits(A[i]&~block):
            yield from go(p+(j,),block|A[i]|1<<i)
    for i in range(len(A)):
        yield from go((i,),1<<i)

def one(A,U):
    cl=[a|1<<i for i,a in enumerate(A)]
    T=[U&~a for a in cl]
    while all(T):
        Q=[sum(1<<r for r in bits(U) if cl[r]&s) for s in T]
        W=T[:]
        for i,m in enumerate(cl):
            for j in bits(m): W[i]&=Q[j]
        if W==T:return True
        T=W
    return False

def two(A,U):
    n=len(A)
    cl=[a|1<<i for i,a in enumerate(A)]
    moves=[list(bits(m)) for m in cl]
    T=[[U&~(a|b) for b in cl] for a in cl]
    @lru_cache(None)
    def pred(s):
        if not s:return 0
        b=s&-s
        return (cl[b.bit_length()-1]&U)|pred(s-b)
    while all(all(row) for row in T):
        M=[[pred(s) for s in row] for row in T]
        I=[[0]*n for _ in A]
        for i,row in enumerate(I):
            for j in range(n):
                u=U
                for a in moves[i]:u&=M[a][j]
                row[j]=u
        W=[row[:] for row in T]
        for i,row in enumerate(W):
            for j in range(n):
                for b in moves[j]:row[j]&=I[i][b]
        if T==W:return True
        T=W
    return False

def sub(A,U):
    vs=list(bits(U))
    return tuple(sum(1<<t for t,j in enumerate(vs) if A[i]&(1<<j)) for i in vs)
def graph(A):
    return nx.from_dict_of_lists({i:list(bits(a)) for i,a in enumerate(A)})

def rooted(B,C,d,deadline):
    k=len(B)
    w=k
    n=k+1+d
    X=range(k+1,n)
    S=[]
    for s in range(1,1<<k):
        if s.bit_count()>=d or any(B[i].bit_count()>=d for i in bits(s)):continue
        H=grow(B,s)
        if not next(paths6(grow(H,1<<k)),None) and one(H,C):S.append(s)
    if not S:return [],True,Counter()
    S=set(S)
    G=graph(B)
    for i in G:G.nodes[i]['marked']=bool(C&(1<<i))
    gm=nx.isomorphism.GraphMatcher(G,G,node_match=lambda a,b:a==b)
    first=set(S)
    for p in gm.isomorphisms_iter():
        first={s for s in first if s<=sum(1<<p[i] for i in bits(s))}
    F=[[1]]
    top=1
    def var():
        nonlocal top
        top+=1
        return top
    def add(*ls):
        if 1 not in ls:F.append([v for v in ls if v!=-1])
    def conj(a,b):
        if -1 in (a,b) or a==-b:return -1
        if a==1:return b
        if b==1 or a==b:return a
        z=var()
        add(-z,a);add(-z,b)
        return z
    E=[[1]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        if j<w:e=1 if B[i]&(1<<j) else -1
        elif w in (i,j):e=1 if i==w else -1
        elif i<w:
            ts={(s>>i)&1 for s in (first if j==w+1 else S)}
            e=var() if len(ts)==2 else (1 if 1 in ts else -1)
        else:e=var()
        E[i][j]=E[j][i]=e
    for i in range(n):
        slots=d-sum(i!=j and e==1 for j,e in enumerate(E[i]))
        if slots<0:return [],True,Counter()
        for part in combinations([e for e in E[i] if e>1],slots+1):
            add(*(-v for v in part))
    for x in X:
        allowed=first if x==w+1 else S
        for s in range(1<<k):
            if s not in allowed:
                add(*(-E[x][i] if s&(1<<i) else E[x][i] for i in range(k)))
    for D in comps(B,(1<<k)-1):
        add(*(E[x][i] for x in X for i in bits(D)))
    for x,y in combinations(X,2):
        eq=1
        for z in list(reversed(range(k)))+[i for i in X if i not in (x,y)]:
            a,b=E[x][z],E[y][z]
            if a==b:continue
            add(-eq,-a,b)
            nxt=var()
            add(-eq,a,b,nxt);add(-eq,-a,-b,nxt)
            eq=nxt
    for a in range(n):
        for b in range(n):
            if a!=b:add(*(conj(E[a][j],-E[b][j]) for j in range(n) if j not in (a,b)))
    if [] in F:return [],True,Counter()
    T={};P={};I={}
    for a in range(n):
        for b in range(a,n):
            ts=[]
            for r in range(n):
                t=-1 if 1 in (E[a][r],E[b][r]) else var()
                T[a,b,r]=T[b,a,r]=t
                P[a,b,r]=P[b,a,r]=var()
                if t!=-1:
                    add(-t,-E[a][r]);add(-t,-E[b][r])
                    ts.append(t)
            add(*ts)
    for a in range(n):
        for b in range(n):
            for r in range(n):I[a,b,r]=var()
    for a in range(n):
        for b in range(n):
            for r in range(n):
                t,u=T[a,b,r],I[a,b,r]
                for j in range(n):
                    if t!=-1 and E[a][j]!=-1:add(-t,-E[a][j],I[j,b,r])
                    if E[b][j]!=-1:add(-u,-E[b][j],P[a,j,r])
                if a<=b:add(-P[a,b,r],*(conj(E[r][j],T[a,b,j]) for j in range(n)))
    found=[]
    stats=Counter()
    full=(1<<n)-1
    with Solver(name='cadical195',bootstrap_with=F) as solver:
        def block(model,U):
            solver.add_clause([-E[i][j] if E[i][j] in model else E[i][j]
                               for i,j in combinations(bits(U),2) if E[i][j]>1])
        while time.monotonic()<deadline:
            solver.conf_budget(1800)
            sat=solver.solve_limited()
            if sat is None:continue
            if not sat:return found,True,stats
            model=set(solver.get_model())
            A=tuple(sum(1<<j for j in range(n) if i!=j and E[i][j] in model)
                    for i in range(n))
            bad=list(paths6(A))
            if bad:
                stats["P6_models"]+=1
                for p in bad:
                    solver.add_clause([(-E[p[i]][p[j]] if j==i+1 else E[p[i]][p[j]])
                                       for i,j in combinations(range(6),2) if abs(E[p[i]][p[j]])>1])
                continue
            for v in range(n):
                U=full^(1<<v)
                if next(comps(A,U))!=U:continue
                H=sub(A,U)
                if two(H,(1<<(n-1))-1):
                    block(model,U)
                    stats["hard_parent_cuts"]+=1
                    break
            else:
                assert two(A,full)
                found.append(A)
                block(model,full)
    return found,False,stats

deadline=time.monotonic()+261
atlas=nx.graph_atlas_g()
reps=[]
for d in (8,7,6):
    k=13-d
    stat=Counter()
    pending=[]
    for idx,g in enumerate(atlas):
        if len(g)!=k:continue
        B=tuple(sum(1<<j for j in g[i]) for i in range(k))
        if max(map(int.bit_count,B))>d or next(paths6(B),None):continue
        for C in comps(B,(1<<k)-1):
            if C.bit_count()<4 or not one(B,C):continue
            stat["marked_seeds"]+=1
            if time.monotonic()>=deadline:
                pending.append((idx,C));continue
            found,done,counts=rooted(B,C,d,min(deadline,time.monotonic()+3))
            stat.update(counts)
            stat["exhausted"]+=int(done)
            if not done:pending.append((idx,C))
            for A in found:
                G=graph(A)
                if any(nx.is_isomorphic(G,H) for H in reps):continue
                reps.append(G)
                print("new hard residual with no hard parent",d,A,flush=True)
    print("outer Delta 8; inner degree",d,"ledger",dict(stat),
          "unfinished marked atlas seeds",pending,flush=True)
```

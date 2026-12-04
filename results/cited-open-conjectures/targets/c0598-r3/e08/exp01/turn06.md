```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
import time
import networkx as nx
from pysat.solvers import Solver

# Delta=10, |R|=12, missing slice: R has no induced Petersen.
# By the order-10 and order-11 results, such an R with c(R)>2 is
# induced-minimal among connected graphs with c>2. Apply the component
# projection rule again, now with one guard and ONE roamer in R.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def grow(A,s):
    return tuple(a | (((s>>i)&1)<<len(A)) for i,a in enumerate(A))+(s,)

def paths6(A):
    def go(p,blocked):
        if len(p)==6:
            if p[0]<p[-1]:
                yield p
            return
        i=p[-1]
        for j in bits(A[i] & ~blocked):
            yield from go(p+(j,),blocked | A[i] | (1<<i))
    for i in range(len(A)):
        yield from go((i,),1<<i)

def comps(A,s):
    while s:
        todo=s & -s
        c=0
        while todo:
            b=todo & -todo
            c |= b
            todo=(todo-b) | (A[b.bit_length()-1] & s & ~c)
        yield c
        s &= ~c

def one_escape(A,U):
    cl=[s | (1<<i) for i,s in enumerate(A)]
    T=[U & ~s for s in cl]
    while all(T):
        reply=[sum(1<<r for r in bits(U) if cl[r]&s) for s in T]
        W=T[:]
        for i in range(len(A)):
            for j in bits(cl[i]):
                W[i] &= reply[j]
        if W==T:
            return True
        T=W
    return False

def digraph(A):
    return nx.from_dict_of_lists({i:list(bits(a)) for i,a in enumerate(A)})

def search(B,d,deadline):
    k=len(B)
    w=k
    n=k+1+d
    X=range(k+1,n)
    U=(1<<k)-1
    S=[]
    for s in range(1,U+1):
        if s.bit_count()>=d or any(B[i].bit_count()>=d for i in bits(s)):
            continue
        H=grow(B,s)
        if next(paths6(grow(H,1<<k)),None) is None and one_escape(H,U):
            S.append(s)
    if not S:
        return [],True,Counter()
    G=digraph(B)
    auto=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    first={s for s in S if all(s<=sum(1<<f[i] for i in bits(s)) for f in auto)}
    F=[[1]]
    top=1
    def var():
        nonlocal top
        top+=1
        return top
    def add(*ls):
        if 1 not in ls:
            F.append([j for j in ls if j!=-1])
    def conj(a,b):
        if -1 in (a,b) or a==-b: return -1
        if a==1: return b
        if b==1 or a==b: return a
        z=var()
        add(-z,a)
        add(-z,b)
        return z

    E=[[1]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        if j<k: e=1 if (B[i]>>j)&1 else -1
        elif w in (i,j): e=1 if i==w else -1
        else: e=var()
        E[i][j]=E[j][i]=e
    for i in range(n):
        slots=d-sum(i!=j and e==1 for j,e in enumerate(E[i]))
        unk=[e for e in E[i] if e>1]
        if slots<0: return [],True,Counter()
        for sub in combinations(unk,slots+1):
            add(*(-v for v in sub))
    for x in X:
        sel=[]
        for s in (first if x==k+1 else S):
            a=var()
            sel.append(a)
            for i in range(k):
                add(-a,E[x][i] if (s>>i)&1 else -E[x][i])
        add(*sel)

    # Minimize the sorted B masks first, and then the edge string of X.
    # Among equal masks this breaks symmetries from interchanging vertices.
    for x,y in combinations(X,2):
        eq=1
        for z in list(reversed(range(k)))+[i for i in X if i!=x and i!=y]:
            a,b=E[x][z],E[y][z]
            add(-eq,-a,b)
            nxt=var()
            add(-eq,a,b,nxt)
            add(-eq,-a,-b,nxt)
            eq=nxt

    for a in range(n):
        for b in range(n):
            if a!=b:
                add(*(conj(E[a][j],-E[b][j]) for j in range(n) if j not in (a,b)))

    # Closed, placement-covering relation for evasion against two unrestricted
    # cops. Intermediate predicates factor simultaneous moves, including passes.
    T,P,I={},{},{}
    for a in range(n):
        for b in range(a,n):
            ts=[]
            for r in range(n):
                t=-1 if 1 in (E[a][r],E[b][r]) else var()
                T[a,b,r]=T[b,a,r]=t
                P[a,b,r]=P[b,a,r]=var()
                if t!=-1:
                    add(-t,-E[a][r])
                    add(-t,-E[b][r])
                    ts.append(t)
            add(*ts)
    for a in range(n):
        for b in range(n):
            for r in range(n):
                I[a,b,r]=var()
    for a in range(n):
        for b in range(n):
            for r in range(n):
                t,u=T[a,b,r],I[a,b,r]
                for j in range(n):
                    if t!=-1 and E[a][j]!=-1:
                        add(-t,-E[a][j],I[j,b,r])
                    if E[b][j]!=-1:
                        add(-u,-E[b][j],P[a,j,r])
                if a<=b:
                    add(-P[a,b,r],*(conj(E[r][j],T[a,b,j]) for j in range(n)))

    solutions=[]
    stats=Counter()
    with Solver(name="cadical195",bootstrap_with=F) as solver:
        while time.monotonic()<deadline:
            solver.conf_budget(3000)
            sat=solver.solve_limited()
            if sat is None: continue
            if not sat: return solutions,True,stats
            model=set(solver.get_model())
            A=tuple(sum(1<<j for j in range(n) if i!=j and E[i][j] in model)
                    for i in range(n))
            bad=list(paths6(A))
            if bad:
                stats["models_with_P6"]+=1
                for p in bad:
                    solver.add_clause([(-E[p[i]][p[j]] if j==i+1 else E[p[i]][p[j]])
                                       for i,j in combinations(range(6),2)
                                       if abs(E[p[i]][p[j]])>1])
                continue
            allhard=True
            for h in range(n):
                anti=((1<<n)-1) & ~(A[h] | (1<<h))
                for C in comps(A,anti):
                    if C.bit_count()<4 or not one_escape(A,C):
                        allhard=False
                        break
                if not allhard: break
            if allhard: solutions.append(A)
            else: stats["failed_other_vertex_component"]+=1
            solver.add_clause([(-E[i][j] if E[i][j] in model else E[i][j])
                               for i,j in combinations(range(n),2) if E[i][j]>1])
    return solutions,False,stats

start=time.monotonic()
atlas=nx.graph_atlas_g()
reps=[]
for d in (7,6,5,4):
    k=11-d
    counts=Counter()
    pending=[]
    for idx,g in enumerate(atlas):
        if len(g)!=k or not nx.is_connected(g): continue
        B=tuple(sum(1<<j for j in g[i]) for i in range(k))
        if max(map(int.bit_count,B))>d or next(paths6(B),None) or not one_escape(B,(1<<k)-1):
            continue
        counts["inner_residuals"]+=1
        if time.monotonic()>start+264:
            pending.append(idx)
            continue
        ans,done,stats=search(B,d,min(start+264,time.monotonic()+3.5))
        counts.update(stats)
        counts["exhausted"]+=int(done)
        if not done: pending.append(idx)
        for A in ans:
            counts["models_passing_all_tests"]+=1
            G=digraph(A)
            if not any(nx.is_isomorphic(G,H) for _,H in reps):
                reps.append((A,G))
    print("outer Delta 10; inner degree, |B|",d,k,dict(counts),
          "unfinished graph_atlas_g indices",pending,flush=True)
print("distinct surviving core masks",[A for A,_ in reps],flush=True)

# Independently retest the two-roamer game on these residuals and on all
# legal one-row attachments. A row failing this test cannot occur even
# if every other exterior vertex and edge is later added.
import numpy as np
def two_escape(A,U):
    n=len(A)
    cl=[a | 1<<i for i,a in enumerate(A)]
    safe=np.array([U & ~a for a in cl],dtype=np.int32)
    T=safe[:,None]&safe[None,:]
    moves=[list(bits(a)) for a in cl]
    width=max(map(len,moves))
    ix=np.array([m+[m[0]]*(width-len(m)) for m in moves],dtype=np.intp)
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
        for k,t in enumerate(tabs): M|=t[(T>>(4*k))&15]
        M=np.bitwise_and.reduce(M[ix],axis=1)
        M=np.bitwise_and.reduce(M.T[ix],axis=1).T
        W=T&M
        if np.array_equal(T,W): return True
        T=W
    return False

for A,G in reps:
    assert two_escape(A,4095)
    valid=0
    live=[]
    for s in range(1,4096):
        if s.bit_count()>=10: continue
        H=grow(A,s)
        if next(paths6(grow(H,1<<12)),None): continue
        valid+=1
        if two_escape(H,4095): live.append(s)
    print("R",A,"degree/path-legal nonempty rows",valid,
          "rows surviving exact two-roamer test",live,flush=True)
```

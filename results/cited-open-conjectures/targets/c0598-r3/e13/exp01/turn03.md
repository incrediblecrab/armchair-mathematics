```python
from pathlib import Path
src = r'''
import itertools as it
from functools import lru_cache
import networkx as nx
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Solver

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def add(a,m):
    return tuple(v|(((m>>i)&1)<<len(a)) for i,v in enumerate(a))+(m,)

def p6(a):
    def rec(v,available,k):
        if k==5:
            return bool(a[v]&available)
        return any(rec(j,available&~a[v]&~(1<<j),k+1) for j in bits(a[v]&available))
    return any(rec(i,((1<<len(a))-1)^(1<<i),1) for i in range(len(a)))

def park(a,Q):
    N=tuple(x|(1<<i) for i,x in enumerate(a))
    S=[Q&~x for x in N]
    while True:
        reply=[sum(1<<r for r in bits(Q) if N[r]&s) for s in S]
        T=S.copy()
        for i in range(len(a)):
            for j in bits(N[i]):
                T[i]&=reply[j]
        if T==S:
            return all(S)
        S=T

atlas=nx.graph_atlas_g()
def core(i):
    G=atlas[i]
    a=tuple(sum(1<<v for v in G[j]) for j in range(len(G)))
    if p6(a): return
    for C in nx.connected_components(G):
        Q=sum(1<<v for v in C)
        if len(C)>=4 and park(a,Q): return a,Q

def profiles(i):
    a,Q=core(i)
    w=len(a)
    base=add(add(a,0),0)
    def ok(b): return not p6(b) and park(b,Q)
    M=[m for m in range(1<<w) if m&Q and ok(add(base,m|(1<<w)))]
    L={}
    for j,x in enumerate(M):
        b=add(base,x|(1<<w))
        for y in M[j:]:
            for same in (0,1):
                for e in (0,1):
                    flag=ok(add(b,y|(1<<(w if same else w+1))|(e<<len(b))))
                    L[x,y,same,e]=L[y,x,same,e]=flag
    return a,Q,M,L

def audit(i):
    a,Q,M,L=profiles(i)
    pool=IDPool()
    V=pool.id
    cnf=[]
    P=lambda s,m: V(('p',s,m))
    q=list(bits(Q))
    N=[(x|(1<<j))&Q for j,x in enumerate(a)]
    for s,cap in enumerate((9,13-len(a))):
        rows=[P(s,m) for m in M]
        # If this shore has no exit incident to Q, its guard can walk in
        # and assist the rover while the other guard covers every exit.
        cnf.append(rows)
        cnf+=CardEnc.atmost(rows,bound=min(cap,len(M)),vpool=pool).clauses
        for x,y in it.combinations(M,2):
            if not (L[x,y,1,0] or L[x,y,1,1]):
                cnf.append([-P(s,x),-P(s,y)])
    for x,y in it.product(M,repeat=2):
        if not (L[x,y,0,0] or L[x,y,0,1]):
            cnf.append([-P(0,x),-P(1,y)])
    for r in range(len(a)):
        rows=[P(s,m) for s,m in it.product((0,1),M) if m&(1<<r)]
        if rows:
            cnf+=CardEnc.atmost(rows,bound=min(len(rows),9-a[r].bit_count()),vpool=pool).clauses

    # State keys: (0,z) both guards parked; (1,s,x,z) departed guard
    # on row x of side s; (2,s,z,t) two cops in Q, other guard parked.
    def g(z): return (0,z)
    def row(s,x,z): return (1,s,x,z)
    def pair(s,z,t): return (2,s,min(z,t),max(z,t))
    def T(C,r): return V(('state',C,r))
    def safe(C):
        if C[0]==0: return Q&~N[C[1]]
        if C[0]==1: return Q&~C[2]&~N[C[3]]
        return Q&~N[C[2]]&~N[C[3]]
    def exits(C,r):
        if not C[0]: return []
        k,s,x,z=C
        if k==1:
            return [P(s,y) for y in M if (y>>r)&1 and not (y>>z)&1 and L[x,y,1,0]]
        return [P(s,y) for y in M if (y>>r)&1 and not (y>>z)&1 and not (y>>x)&1]
    @lru_cache(None)
    def reply(C,r):
        v=V(('reply',C,r))
        cnf.append([-v]+exits(C,r)+[T(C,t) for t in bits(N[r]&safe(C))])
        return v
    def moves(C):
        if C[0]==0:
            z=C[1]
            for t in bits(N[z]):
                yield g(t),0
                for s,x in it.product((0,1),M):
                    yield row(s,x,t),P(s,x)
        elif C[0]==1:
            _,s,x,z=C
            for t in bits(N[z]):
                yield g(t),0
                yield row(s,x,t),0
                for j in bits(x&Q):
                    yield pair(s,j,t),0
        else:
            _,s,x,z=C
            for j,t in it.product(bits(N[x]),bits(N[z])):
                yield pair(s,j,t),0
    states=[g(z) for z in q]
    states += [row(s,x,z) for s,x,z in it.product((0,1),M,q)]
    states += [pair(s,x,z) for s in (0,1) for x,z in it.combinations_with_replacement(q,2)]
    for z in q:
        cnf.append([T(g(z),r) for r in bits(safe(g(z)))])
    for C in states:
        for D,p in set(moves(C)):
            for r in bits(safe(C)):
                cnf.append([-T(C,r),reply(D,r)]+([-p] if p else []))
    with Solver(name='g4',bootstrap_with=cnf) as slv:
        if not slv.solve(): return ('UNSAT',len(M),len(cnf))
        m=set(slv.get_model())
        return ('SAT',len(M),[[x for x in M if P(s,x) in m] for s in (0,1)])
'''
Path("guard24_exp.py").write_text(src)
import guard24_exp as e
for i in [16,28,37,38,43,44,48,63,75,76,85,90,91,96,98,99]:
    print(i,e.audit(i),flush=True)
```

```python
import itertools as it
import time
from pathlib import Path
from functools import lru_cache
import networkx as nx
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Solver

src = r'''
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def add(a,m):
    return tuple(x|(((m>>i)&1)<<len(a)) for i,x in enumerate(a))+(m,)

def p6(a):
    def rec(v,F,k):
        U=a[v]&F
        if k==5: return bool(U)
        H=F&~a[v]
        return any(rec(j,H,k+1) for j in bits(U))
    return any(rec(i,((1<<len(a))-1)^(1<<i),1) for i in range(len(a)))

def park(a,Q):
    N=[v|1<<j for j,v in enumerate(a)]
    nb=[0]*(Q+1)
    for m in range(1,Q+1):
        b=m&-m
        nb[m]=nb[m-b]|(N[b.bit_length()-1]&Q)
    S=[Q&~x for x in N]
    while True:
        T=S.copy()
        for j,F in enumerate(N):
            for v in bits(F):
                T[j]&=nb[S[v]]
            if not T[j]: return False
        if S==T: return True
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
    A=add(add(a,0),0)
    def ok(b): return not p6(b) and park(b,Q)
    M=[m for m in range(1<<w) if m&Q and ok(add(A,m|1<<w))]
    autos=nx.algorithms.isomorphism.GraphMatcher(atlas[i],atlas[i]).isomorphisms_iter()
    images=[{m:sum(1<<f[j] for j in bits(m)) for m in M} for f in autos]
    L={}
    for j,x in enumerate(M):
        b=add(A,x|1<<w)
        for y in M[j:]:
            if (x,y,0,0) in L: continue
            orbit={(f[x],f[y]) for f in images}
            for s,e in it.product(range(2),repeat=2):
                val=ok(add(b,y|(1<<(w if s else w+1))|(e<<len(b))))
                for X,Y in orbit: L[X,Y,s,e]=L[Y,X,s,e]=val
    return a,Q,M,L

def audit(i):
    a,Q,M,L=profiles(i)
    q=list(bits(Q))
    N=[(x|1<<j)&Q for j,x in enumerate(a)]
    pool=IDPool()
    V=pool.id
    cnf=[]
    P=lambda s,m: V(('p',s,m))
    for s,cap in enumerate((9,13-len(a))):
        rows=[P(s,m) for m in M]
        cnf.append(rows)
        cnf+=CardEnc.atmost(rows,bound=min(cap,len(M)),vpool=pool).clauses
        for x,y in it.combinations(M,2):
            if not (L[x,y,1,0] or L[x,y,1,1]):
                cnf.append([-P(s,x),-P(s,y)])
    for x,y in it.product(M,repeat=2):
        if not (L[x,y,0,0] or L[x,y,0,1]):
            cnf.append([-P(0,x),-P(1,y)])
    for r in range(len(a)):
        rows=[P(s,m) for s,m in it.product((0,1),M) if m>>r&1]
        if rows:
            cnf+=CardEnc.atmost(rows,bound=min(len(rows),9-a[r].bit_count()),vpool=pool).clauses

    def g(z): return (0,z)
    def row(s,x,z): return (1,s,x,z)
    def pair(s,z,t): return (2,s,min(z,t),max(z,t))
    def gr(s,x): return (3,s,x)
    def T(C,r): return V(('state',C,r))
    def safe(C):
        if C[0]==0: return Q&~N[C[1]]
        if C[0]==3: return Q&~C[2]
        if C[0]==1: return Q&~C[2]&~N[C[3]]
        return Q&~N[C[2]]&~N[C[3]]
    def exits(C,r):
        if C[0] in (0,3): return []
        k,s,x,z=C
        if k==1:
            return [P(s,y) for y in M if y>>r&1 and not y>>z&1 and L[x,y,1,0]]
        return [P(s,y) for y in M if y>>r&1 and not y>>z&1 and not y>>x&1]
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
            for s,x in it.product((0,1),M):
                if x>>z&1: yield gr(s,x),P(s,x)
        elif C[0]==3:
            _,s,x=C
            for t in bits(x&Q):
                yield g(t),0
                for side,y in it.product((0,1),M):
                    yield row(side,y,t),P(side,y)
        elif C[0]==1:
            _,s,x,z=C
            for t in bits(N[z]):
                yield g(t),0
                yield row(s,x,t),0
                for j in bits(x&Q):
                    yield pair(s,j,t),0
            for side,y in it.product((0,1),M):
                if y>>z&1: yield gr(side,y),P(side,y)
        else:
            _,s,x,z=C
            for j,t in it.product(bits(N[x]),bits(N[z])):
                yield pair(s,j,t),0
            for x0,z0 in ((x,z),(z,x)):
                for y in M:
                    if y>>x0&1:
                        for t in bits(N[z0]): yield row(s,y,t),P(s,y)
    states=[g(z) for z in q]
    states += [gr(s,x) for s,x in it.product((0,1),M)]
    states += [row(s,x,z) for s,x,z in it.product((0,1),M,q)]
    states += [pair(s,x,z) for s in (0,1) for x,z in it.combinations_with_replacement(q,2)]
    for C in states:
        rr=list(bits(safe(C)))
        if C[0] in (0,3):
            cnf.append(([ -P(C[1],C[2])] if C[0]==3 else [])+[T(C,r) for r in rr])
        for D,p in set(moves(C)):
            for r in rr:
                cnf.append([-T(C,r),reply(D,r)]+([-p] if p else []))
    with Solver(name='g4',bootstrap_with=cnf) as slv:
        if not slv.solve(): return ('UNSAT',len(M),len(cnf))
        m=set(slv.get_model())
        return ('SAT',len(M),[[x for x in M if P(s,x) in m] for s in (0,1)])
'''
imports='import itertools as it\nfrom functools import lru_cache\nimport networkx as nx\nfrom pysat.formula import IDPool\nfrom pysat.card import CardEnc\nfrom pysat.solvers import Solver\n'
Path('guard24b.py').write_text(imports+src)
exec(src)
start=time.monotonic()
for i in [16,28,37,38,43,44,48]+[j for j in range(53,209) if len(atlas[j])==6 and core(j)]:
    if time.monotonic()-start>255:
        print('deferred starting at',i)
        break
    print(i,audit(i),flush=True)
```

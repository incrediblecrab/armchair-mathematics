```python
import itertools as it
from collections import Counter
import networkx as nx
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(a,m):
    return tuple(x | (((m >> i) & 1) << len(a)) for i,x in enumerate(a)) + (m,)

def p6(a):
    def rec(v,allowed,k):
        return k == 6 or any(rec(j,allowed & ~a[v] & ~(1<<j),k+1)
                             for j in bits(a[v]&allowed))
    return any(rec(v, ((1<<len(a))-1) ^ (1<<v),1) for v in range(len(a)))

def park(a,Q):
    N = tuple(x | (1<<i) for i,x in enumerate(a))
    S = [Q & ~x for x in N]
    while True:
        reply = [sum(1<<r for r in bits(Q) if N[r]&s) for s in S]
        T = S.copy()
        for i in range(len(a)):
            for j in bits(N[i]):
                T[i] &= reply[j]
        if T == S:
            return S
        S = T

def audit(G,d):
    w = len(G)
    a = tuple(sum(1<<v for v in G[i]) for i in range(w))
    if p6(a):
        return
    Q = next((sum(1<<v for v in C) for C in nx.connected_components(G)
              if len(C)>=4 and all(park(a,sum(1<<v for v in C)))),0)
    if not Q:
        return
    q = tuple(bits(Q))
    base = add(add(a,0),0)
    h,u = w,w+1
    def ok(b):
        return not p6(b) and all(park(b,Q))
    M = [m for m in range(1<<w) if m&Q and ok(add(base,m|(1<<h)))]
    allowed = {}
    for i,x in enumerate(M):
        b = add(base,x | (1<<h))
        for y in M[i:]:
            for same in (False,True):
                for e in (0,1):
                    flag = ok(add(b,y | (1<<(h if same else u)) | (e<<len(b))))
                    allowed[x,y,same,e] = allowed[y,x,same,e] = flag
    pool = IDPool()
    V = pool.id
    cnf = []
    P = lambda side,m: V(('row',side,m))
    S = lambda z,r: V(('root',z,r))
    B = lambda z,r: V(('reset',z,r))
    N = [m | (1<<i) for i,m in enumerate(a)]
    for side in (0,1):
        cnf.append([P(side,m) for m in M])
        cap = 9 if side==0 else d
        cnf += CardEnc.atmost([P(side,m) for m in M],bound=min(cap,len(M)),vpool=pool).clauses
        for x,y in it.combinations(M,2):
            if not any(allowed[x,y,True,e] for e in (0,1)):
                cnf.append([-P(side,x),-P(side,y)])
    for x,y in it.product(M,repeat=2):
        if not any(allowed[x,y,False,e] for e in (0,1)):
            cnf.append([-P(0,x),-P(1,y)])
    for r in range(w):
        entries = [P(s,m) for s in (0,1) for m in M if m>>r&1]
        cap = min(len(entries),9-a[r].bit_count())
        if entries:
            cnf += CardEnc.atmost(entries,bound=cap,vpool=pool).clauses
    for z in q:
        cnf.append([S(z,r) for r in bits(Q&~N[z])])
        for r in q:
            if N[z]>>r&1:
                cnf += [[-S(z,r)],[-B(z,r)]]
            else:
                for zz in bits(N[z]&Q):
                    reply = [S(zz,t) for t in bits(N[r]&Q&~N[zz])]
                    cnf += [[-S(z,r)]+reply,[-B(z,r)]+reply]
    # Leave one guard, move the rover in Q, then optionally reset the guard.
    # Only private rows of the departing guard's shore can be safe exits.
    for side,x,z in it.product((0,1),M,q):
        for r in bits(Q&~N[z]):
            for zz in bits(Q&N[z]):
                internal = [B(zz,t) for t in bits(N[r]&Q&~N[zz]&~x)]
                exits = [P(side,y) for y in M
                         if y>>r&1 and not(y>>zz&1) and allowed[x,y,True,0]]
                cnf.append([-S(z,r),-P(side,x)]+internal+exits)
    with Solver(name='g4',bootstrap_with=cnf) as solver:
        if not solver.solve():
            return (len(M),'UNSAT')
        model = set(solver.get_model())
        return (len(M),'SAT',[[m for m in M if P(s,m) in model] for s in (0,1)])
    
for i,G in enumerate(nx.graph_atlas_g()):
    if len(G) in (4,5):
        result = audit(G,13-len(G))
        if result:
            print('atlas',i,'d',13-len(G),'private masks, two-turn support:',result,flush=True)
```

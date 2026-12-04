```python
from itertools import product
from time import monotonic
from pysat.solvers import Solver

# A cyclic word's occurring length-four windows form a nonempty closed
# walk in the order-three de Bruijn graph. They therefore contain a simple
# directed cycle of windows. Unlike open-window tests, this relaxation
# enforces closure; it simultaneously covers every possible factor length.
G = [w for w in product(range(5), repeat=4)
     if all(a != b for a,b in zip(w,w[1:]))]
m = len(G)
def lit(t,i): return 1+t*m+i
def link(x,y):
    # x=(pred(i),i,succ(i),succ^2(i)); analogous for y.
    # An ordered pair forces the forward bridge i -> succ(j) here.
    return x[1] != y[2] and x[0] != y[3]
adj = [[j for j,y in enumerate(G) if y[:3] == x[1:]] for x in G]
pre = [[j for j,y in enumerate(G) if y[1:] == x[:3]] for x in G]
ok = [sum(1<<j for j,y in enumerate(G) if link(x,y)) for x in G]
rev = [sum(1<<j for j,y in enumerate(G) if link(y,x)) for x in G]
s = Solver(name="cadical195")
for t in range(3):
    s.add_clause([lit(t,i) for i in range(m)])
    for i in range(m):
        s.add_clause([-lit(t,i)]+[lit(t,j) for j in adj[i]])
        s.add_clause([-lit(t,i)]+[lit(t,j) for j in pre[i]])
# Color symmetry: some window of the first cycle is in restricted-growth form.
def canonical(w):
    names={}
    return tuple(names.setdefault(x,len(names)) for x in w)
s.add_clause([lit(0,i) for i,w in enumerate(G) if canonical(w)==w])

def subcycle(S):
    order=[]; pos={}; i=min(S)
    while i not in pos:
        pos[i]=len(order); order.append(i)
        i=next(j for j in adj[i] if j in S)
    return order[pos[i]:]

def violations(U,V,W):
    wm=sum(1<<z for z in W)
    for x in U:
        for y in V:
            if (ok[x]>>y)&1:
                b=ok[y]&rev[x]&wm
                while b:
                    low=b&-b
                    yield x,y,low.bit_length()-1
                    b-=low

start=monotonic()
calls=blocks=0
while monotonic()-start<180:
    s.conf_budget(30000)
    res=s.solve_limited()
    calls+=1
    if res is None: continue
    if not res:
        print("UNSAT: cyclically ordered triple always has a forced three-cut merge")
        break
    M=set(s.get_model())
    sets=[{i for i in range(m) if lit(t,i) in M} for t in range(3)]
    cycles=[subcycle(S) for S in sets]
    triples=list(violations(*cycles))
    if not triples:
        words=[[G[i][1] for i in C] for C in cycles]
        for C,w in zip(cycles,words):
            n=len(w)
            assert all(G[i]==tuple(w[(j+d)%n] for d in (-1,0,1,2))
                       for j,i in enumerate(C))
        print("closed periodic residual; NOT a non-Hamiltonian graph:",words)
        print("forced three-cut exchanges",len(triples),
              "of",len(words[0])*len(words[1])*len(words[2]))
        break
    # Add valid clauses also for all simultaneous permutations of the colors.
    # Reuse the solver across iterations; no file persistence required.
    from itertools import permutations
    if calls==1 or 'renamings' not in globals():
        index={w:i for i,w in enumerate(G)}
        renamings=[[index[tuple(p[x] for x in w)] for w in G]
                   for p in permutations(range(5))]
        added=set()
    for x,y,z in triples[:12]:
        for p in renamings:
            a,b,c=p[x],p[y],p[z]
            for key in ((a,b,c),(b,c,a),(c,a,b)):
                if key not in added:
                    added.add(key)
                    s.add_clause([-lit(t,i) for t,i in enumerate(key)])
                    blocks+=1
else:
    print("budget exhausted; no closure conclusion")
print("solver calls",calls,"checked bridge blockers",blocks,
      "seconds",round(monotonic()-start,2))
s.delete()
```

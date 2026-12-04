```python
from itertools import combinations, product
from collections import Counter
from functools import cache
from pysat.solvers import Solver
import time

codes = [
    3101466357122597, 5241612755493, 18932523557, 20543136293,
    3109729077216805, 18882756213458469, 2687516612150821, 18882756219749925,
    2692070338643493, 11840390686295589, 2692070338126373, 10714482121759269,
    11417588457726501, 10715341111024165, 11417794616156709, 10714516477303333,
]

@cache
def decode(g):
    n = next(n for n in range(2, 12) if n*(n-1)//2 >= g.bit_length())
    return n, [(i,j) for j in range(1,n) for i in range(j)
               if g >> (j*(j-1)//2+i) & 1]

def glue(word):
    k = len(word)
    adj = [set() for _ in range(1+2*k)]
    for i, signed in enumerate(word):
        j = (i+1) % k
        path = [2+2*i, 1+2*i, 0, 1+2*j, 2+2*j]
        if signed < 0:
            path.reverse()
        n, edges = decode(abs(signed))
        V = path + list(range(len(adj),len(adj)+n-5))
        adj.extend(set() for _ in range(n-5))
        for u,v in edges:
            adj[V[u]].add(V[v])
            adj[V[v]].add(V[u])
    assert len(adj) == 1+sum(decode(abs(s))[0]-3 for s in word)
    return adj

def var(i,c):
    return 4*i+c+1

def clauses(adj):
    for i,ns in enumerate(adj):
        yield [var(i,c) for c in range(4)]
        for a,b in combinations(range(4),2):
            yield [-var(i,a),-var(i,b)]
        # For each (t-1)-set of colors, at least one neighbor is outside it.
        t = min(len(ns),3)
        if t:
            for F in combinations(range(4),t-1):
                yield [var(j,c) for j in ns for c in range(4) if c not in F]

def check(word, rainbow=()):
    adj = glue(word)
    with Solver(name='g4', bootstrap_with=clauses(adj)) as S:
        for i in rainbow:
            for u,v in combinations([0,1+2*i,2+2*i],2):
                for c in range(4):
                    S.add_clause([-var(u,c),-var(v,c)])
        if not S.solve():
            return None
        mod = set(S.get_model())
    phi = [next(c for c in range(4) if var(i,c) in mod) for i in range(len(adj))]
    seen = [len({phi[j] for j in ns}) for ns in adj]
    assert all(s>=min(len(ns),3) for s,ns in zip(seen,adj))
    assert all(len({phi[0],phi[1+2*i],phi[2+2*i]})==3 for i in rainbow)
    return phi,seen

start = time.monotonic()
hist = Counter()
for word in product(codes,repeat=3):
    result = check(word)
    if result is None:
        print("UNRESTRICTED UNSAT: sector edge codes",word,flush=True)
        print("adjacency", [sorted(ns) for ns in glue(word)],flush=True)
        break
    hist[len(result[0])] += 1
else:
    print("unrestricted D*=0, directly verified models by vertex count:",sorted(hist.items()))
    print("total residual minimum-table triples verified:",sum(hist.values()))

# Independent regression: a fixed two-rainbow cut that actually fails, not
# a failed minimum-table proxy. Both 80869925 sectors point toward spoke 2.
example=(20543686181,80869925,-80869925)
ans=check(example)
print("regression signed sectors",example)
print("witness and open-neighborhood counts:",ans)
for r in range(1,4):
    print("rainbow restrictions",[(s,check(example,s) is not None)
                                   for s in combinations(range(3),r)])
print("ordered sector-word counts:",[(k,116294**k) for k in (3,4,5)])
print("seconds",round(time.monotonic()-start,2))
```

```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, gcd, prod
import networkx as nx
from pysat.solvers import Solver

# A reproducible order-70 hub with a bridged class-II base and a root
# where one visible induced color is impossible even locally.
H = nx.Graph()
H.add_edges_from(e for e in combinations(range(4), 2) if e != (0, 3))
H.add_edges_from((i, j) for i in range(4, 7) for j in range(7, 10)
                 if (i, j) != (4, 7))
H.add_edges_from([(4, 10), (7, 10), (3, 10)])
for i in range(5):
    H.add_edges_from([(11+i, 11+(i+1)%5), (11+i, 16+i),
                      (16+i, 16+(i+2)%5)])
H.remove_edge(11, 12)
H.add_edges_from([(11, 21), (12, 21), (0, 21)])
assert nx.is_connected(H) and all(d == 3 for _, d in H.degree())
P = H.copy()
P.remove_edge(1, 2)
P.add_edges_from([(1, 22), (2, 22)])
E = sorted(tuple(sorted(e)) for e in P.edges())
B = [i for i, e in enumerate(E) if set(e) & {1, 2}]
R = [i for i, e in enumerate(E) if 22 in e]
L = nx.line_graph(P)
def distances(G):
    return {tuple(sorted(e)): {tuple(sorted(f)): d for f, d in row.items()}
            for e, row in nx.all_pairs_shortest_path_length(nx.line_graph(G), cutoff=2)}
D = distances(P)
t = lambda i, c: 6*i+c+1
F = []
for i, e in enumerate(E):
    F.append([t(i,c) for c in range(6)])
    F.extend([-t(i,c), -t(i,d)] for c,d in combinations(range(6), 2))
    for j in range(i):
        d = D[e].get(E[j], 3)
        F.extend([-t(i,c), -t(j,c)] for c in range(6) if d <= 1+(c>=2))
with Solver(name="g4", bootstrap_with=F) as S:
    assert not S.solve(assumptions=[-t(i,c) for i in B for c in (3,4,5)])
    assert S.solve(assumptions=[-t(i,c) for i in B for c in (4,5)]
                   + [-t(i,0) for i in R])
    model = set(S.get_model())
    w = [next(c for c in range(6) if t(i,c) in model) for i in range(len(E))]
assert {w[i] for i in B if w[i]>=2} == {2,3}
G, W = nx.Graph(), {}
for j, join in enumerate((0,1,5)):
    for (a,b), c in zip(E,w):
        W[a+23*j,b+23*j] = 1-c if j==1 and c<2 else c
    W[22+23*j,69] = join
G.add_edges_from(W)
assert len(G)==70 and len(W)==105 and all(d==3 for _,d in G.degree())
assert all(e==f or W[e]!=W[f] or d>1+(W[e]>=2)
           for e,row in distances(G).items() for f,d in row.items())
print("p=23 witness: exact b=2, hub D=0; lex lobe edges", E,
      "word", ''.join(map(str,w)), "hub joins 0,1,5; swap 0/1 only in copy 1", flush=True)

# Independent unlabeled count via Burnside, with no graph generation.
# A permutation cycle of length a has floor((a-1)/2) internal edge orbits
# of per-vertex degree 2, plus one of degree 1 if a is even. Between cycles
# of lengths a,b there are gcd(a,b) independent edge orbits, of respective
# per-vertex degrees b/gcd(a,b), a/gcd(a,b).
@lru_cache(None)
def fixed(state):
    if not state:
        return 1
    if sum(a*d for a,d in state)%2:
        return 0
    a, d = state[-1]
    rem = list(state[:-1])

    def external(j, need):
        if not need:
            return fixed(tuple(sorted((s,h) for s,h in rem if h)))
        ans = 0
        for i in range(j, len(rem)):
            s, h = rem[i]
            g = gcd(a,s)
            cost, other = s//g, a//g
            for k in range(1, min(g, need//cost, h//other)+1):
                rem[i] = (s, h-k*other)
                ans += comb(g,k)*external(i+1, need-k*cost)
            rem[i] = (s,h)
        return ans

    return sum(comb((a-1)//2, k)*external(0, d-diam-2*k)
               for diam in range(1+int(a%2==0))
               for k in range(min((a-1)//2, (d-diam)//2)+1))

def partitions(n, least=1):
    if not n:
        yield ()
    for i in range(least, n+1):
        for rest in partitions(n-i, i):
            yield (i,)+rest

def burnside(n, root):
    f = factorial(n)
    numerator = 0
    for part in partitions(n):
        z = prod(a**k*factorial(k) for a,k in Counter(part).items())
        cycles = [(a,3) for a in part]
        if root:
            cycles.append((1,2))
        numerator += (f//z)*fixed(tuple(sorted(cycles)))
    assert numerator%f==0
    return numerator//f

cubic = {n:burnside(n,False) for n in range(0,23,2)}
connected = {}
expected = [0,0,1,4,19,114,839,7618,83134,1059165,15337962,247499216]
for p in range(1,24,2):
    # The unique degree-two vertex determines a unique rooted component;
    # all other components form an arbitrary unlabeled cubic graph.
    total = burnside(p-1,True)
    connected[p] = total-sum(count*cubic[p-k] for k,count in connected.items())
    print("Burnside p, all, connected:",p,total,connected[p],flush=True)
    assert connected[p] == expected[(p-1)//2]
print("Independent census agrees at every order; total connected rooted lobes:",
      sum(connected.values()))
```

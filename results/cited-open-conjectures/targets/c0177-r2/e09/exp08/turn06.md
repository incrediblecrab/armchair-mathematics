```python
from itertools import product, combinations
from collections import Counter
from math import prod
import networkx as nx

R = (1, 1, 2, 3)
pairs = list(combinations(range(5), 2))
words = [w for w in product(range(4), repeat=5)
         if all(w[i] != w[j] or min(j-i, 5-j+i) > R[w[i]] for i,j in pairs)]
plain = [w for w in words if 3 not in w]
assert len(words) == 80 and len(plain) == 10

def lift(P):
    n = len(P[0])
    g = nx.Graph()
    for r in range(2*n):
        nx.add_cycle(g, range(5*r,5*r+5))
    for j,p in enumerate(P):
        for t,u in enumerate(p):
            g.add_edge(5*t+j,5*(n+u)+3*j%5)
    assert nx.is_connected(g) and all(d==3 for _,d in g.degree)
    return g

def check(w,D):
    return all(w[u] != w[v] or D[u][v] > R[w[u]]
               for u,v in combinations(range(len(w)),2))

# Independent exact count for the lifts without a two-edge cut.
# With B absent, no forbidden pair can join different rims on the same side:
# that would require two spokes in a path of length at most two.
def plain_count(P):
    g = lift(P)
    n = len(P[0])
    D = dict(nx.all_pairs_shortest_path_length(g))
    for s in (0,n):
        for a,b in combinations(range(s,s+n),2):
            assert min(D[5*a+i][5*b+j] for i,j in product(range(5), repeat=2)) >= 3
    for t in range(2*n):
        assert all(w[i] != w[j] or D[5*t+i][5*t+j] > R[w[i]]
                   for w in plain for i,j in pairs)
    masks = {}
    for a,b in product(range(n),repeat=2):
        for k,w in enumerate(plain):
            masks[a,b,k] = sum(
                1<<l for l,z in enumerate(plain)
                if all(w[i] != z[j] or D[5*a+i][5*(n+b)+j] > R[w[i]]
                       for i,j in product(range(5),repeat=2)))
    def join(a,avail):
        if a == n:
            return prod(v.bit_count() for v in avail)
        count = 0
        for k in range(len(plain)):
            rem = tuple(v & masks[a,b,k] for b,v in enumerate(avail))
            if all(rem):
                count += join(a+1,rem)
        return count
    return join(0,((1<<len(plain))-1,)*n)

q4 = [tuple((t+k)%4 for t in range(4)) for k in range(4)]+[(1,0,2,3)]
qp = [tuple(range(5)), (1,2,3,4,0), (1,0,3,4,2)]
qt = [tuple((j+1)%5 if t == j else j if t == (j+1)%5 else t
            for t in range(5)) for j in range(5)]
for fam,ops,params in [("F4",q4,["01234","01243","01324"]),
                       ("T5",qt,["01234","01243"]),("P5",qp,["00012"])]:
    for par in params:
        P = tuple(ops[int(k)] for k in par)
        print("EXACT B-FREE COLOURINGS, with 0 and 1 distinguished:",
              fam,par,plain_count(P),flush=True)

# Local lower bound explaining why the 0001 splice can force five B's.
H = lift(((0,),)*5)
H.remove_edge(0,5)
D = dict(nx.all_pairs_shortest_path_length(H))
distn = Counter((a+b).count(3) for a,b in product(words,repeat=2) if check(a+b,D))
assert sum(distn.values()) == 48 and distn[0] == 0
print("PETERSEN MINUS A SPOKE: number of word pairs by B-count",sorted(distn.items()))

for m in (2,3,5):
    n = m+1
    swap = (m,)+tuple(range(1,m))+(0,)
    shift = tuple((t+1)%m for t in range(m))+(m,)
    P = (swap,)+(tuple(range(n)),)*3+(shift,)
    g = lift(P)
    lobes = [set(range(5*t,5*t+5)) | set(range(5*(n+t),5*(n+t)+5))
             for t in range(1,n)]
    assert len(set.union(*lobes)) == 10*m
    assert all(nx.is_isomorphic(g.subgraph(V),H) for V in lobes)
    print("S"+str(m),"0001:",len(lobes),"disjoint induced Petersen-minus-spoke lobes;",
          "unconditional B lower bound",len(lobes))
```

```python
from itertools import combinations
from collections import Counter
from math import comb
import networkx as nx
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

def hexnorm(x, y):
    return max(abs(x), abs(y), abs(x-y))

def residue(x):
    return sum((a & 1) << i for i, a in enumerate(x))

balls = [[(x,y) for x in range(-r,r+1) for y in range(-r,r+1)
          if hexnorm(x,y) <= r] for r in range(7)]
table, Q = [], []
for j in range(7):
    row = Counter()
    for m in range(-j,j+1):
        for n in range(-j,j+1):
            T = max(0,-m,-n)
            r = j-m-n-3*T
            if r < 0:
                continue
            for a,b in balls[r]:
                for c,d in balls[r-hexnorm(a,b)]:
                    x = (a-2*T,b-2*T,c,d,m,n)
                    w = residue(x)
                    row[w] += 1
                    if j <= 2:
                        Q.append((w, x+(1-j,)))
    table.append(row)

def codes():
    for dim in range(7):
        for piv in combinations(range(6),dim):
            free = [(i,q) for i,p in enumerate(piv)
                    for q in range(p+1,6) if q not in piv]
            for flags in range(1 << len(free)):
                B = [1 << p for p in piv]
                for h,(i,q) in enumerate(free):
                    B[i] |= ((flags >> h) & 1) << q
                C = [0]
                for b in B:
                    C += [w ^ b for w in C]
                yield tuple(B), piv, frozenset(C)

def lattice_coordinates(x,B,piv):
    y = list(x)
    for i in range(6):
        if i not in piv:
            t = x[i]-sum(x[p]*((b >> i)&1) for b,p in zip(B,piv))
            assert t % 2 == 0
            y[i] = t//2
    return tuple(y)

def clique_index(K,Y):
    if len(K) <= 1:
        return 1
    if len(K) > 8:
        return 0
    base = Y[K[0]]
    D = sp.Matrix([[u-v for u,v in zip(Y[i],base)] for i in K[1:]])
    H = hermite_normal_form(D)
    return abs(int(H.det())) if H.cols == H.rows else 0

def pack(x):
    return sum(a*64**i for i,a in enumerate(x))

# Work at the bottom facet. The three exceptional points have a sum
# equal to 2*A+O, while their pair fibers may all be singletons.
U = ((0,0,0,0,2,0,-1), (0,0,0,0,0,2,-1), (-4,-4,0,0,-2,-2,-1))
A, O = (-2,-2,0,0,0,0,-1), (0,0,0,0,0,0,-1)
assert tuple(map(sum,zip(*U))) == tuple(2*a+o for a,o in zip(A,O))

negative, clique_pass, cubic = Counter(), Counter(), Counter()
triple_counts, discrepancies, strongest = Counter(), [], None
for B,piv,C in codes():
    L = tuple(sum(table[j][w] for j in range(2*k+1) for w in C)
              for k in range(4))
    h = tuple(sum((-1)**j*comb(8,j)*L[i-j] for j in range(i+1))
              for i in range(4))
    g = []
    for i in range(4):
        g.append(h[i]-sum(comb(7-2*a,i-a)*g[a] for a in range(i)))
    neg = min(g) < 0
    if neg != all(w < 16 for w in C):
        discrepancies.append((B,tuple(g)))
    if not neg:
        continue
    r = len(B)
    negative[r] += 1
    X = [x for w,x in Q if w in C]
    assert len(X) == L[1] and all(x in X for x in (*U,A,O))
    P = [pack(x) for x in X]
    pos = {p:i for i,p in enumerate(P)}
    pairs = Counter(p+q for i,p in enumerate(P) for q in P[i:])
    sizes = tuple(pairs[pack(u)+pack(v)] for u,v in combinations(U,2))
    target = sum(map(pack,U))
    triples = sum(pos.get(target-p-P[j],-1) >= j
                  for i,p in enumerate(P) for j in range(i,len(P)))
    triple_counts[triples] += 1
    if sizes == (1,1,1) and triples >= 2:
        cubic[r] += 1

    # Every singleton pair fiber with distinct endpoints forces an edge
    # in any unimodular triangulation, not just for endpoints on hull edges.
    G = nx.Graph()
    G.add_nodes_from(range(len(P)))
    G.add_edges_from((i,j) for i,j in combinations(range(len(P)),2)
                     if pairs[P[i]+P[j]] == 1)
    Y = [lattice_coordinates(x,B,piv) for x in X]
    witness = None
    for K in nx.find_cliques(G):
        idx = clique_index(K,Y)
        if idx != 1:
            witness = (idx,tuple(X[i] for i in K))
            break
    if witness is None:
        clique_pass[r] += 1
    if B == (1,2,4,8):
        strongest = (B,L,h+h[::-1],tuple(g),sizes,triples,witness)

print("Negative iff C is supported in coordinates 1..4: discrepancies",discrepancies)
for label,stat in (("negative",negative),("pass every singleton-pair clique index",clique_pass),
                   ("isolated cubic triple with alternative decomposition",cubic)):
    print(label,[stat[r] for r in range(7)],"total",sum(stat.values()))
print("Number of unordered decompositions of target triple sum -> number of negative codes:",
      sorted(triple_counts.items()))
print("Full first-four-coordinate code: basis,L,h*,gamma,pair fiber sizes,triple fiber size,clique obstruction",
      strongest)
```

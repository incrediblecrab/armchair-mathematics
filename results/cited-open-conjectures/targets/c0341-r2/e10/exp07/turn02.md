```python
from collections import Counter, defaultdict, deque
from itertools import combinations, product
import networkx as nx
from pysat.solvers import Solver

def e(a, b):
    return min(a, b), max(a, b)

def seed(k, t):
    q = 2*k+1
    n = q*(t+1)+2
    F = []
    for side in (0, 1):
        disk = [tuple(range(n))[::1 if side == 0 else -1]]
        for i in range(1, t+1):
            u = (side-i) % n
            v = (u+q*i+1) % n
            j, = [j for j,f in enumerate(disk) if u in f and v in f]
            f = disk.pop(j)
            a,b = sorted((f.index(u), f.index(v)))
            disk.extend((f[a:b+1], f[b:]+f[:a+1]))
        F.extend(disk)
    return n,F

def incidence(F):
    D = defaultdict(list)
    for i,f in enumerate(F):
        assert len(set(f)) == len(f)
        for u,v in zip(f, f[1:]+f[:1]):
            D[e(u,v)].append((i,u,v))
    assert all(len(z) == 2 and z[0][1:] == z[1][1:][::-1] for z in D.values())
    return D

def single_cycle(n, edges):
    A = [[] for _ in range(n)]
    for u,v in edges:
        A[u].append(v)
        A[v].append(u)
    if any(len(z) != 2 for z in A):
        return False
    seen,p,u = {0},0,A[0][0]
    while u not in seen:
        seen.add(u)
        a,b = A[u]
        p,u = u,(a if b == p else b)
    return u == 0 and len(seen) == n

# Certify ALL face-disjoint batches without enumerating their new diagonals.
# Each square has two ways to connect its inner terminal pair to its outer pair.
for k,t in [(2,7)]+[(3,t) for t in range(4,11)]:
    q = 2*k+1
    n,F = seed(k,t)
    D = incidence(F)
    faceids = {uv:{i for i,*_ in z} for uv,z in D.items()}
    removable = {uv for uv,z in D.items()
                 if len(set(F[z[0][0]]) & set(F[z[1][0]])) == 2}
    H = {e(v,(v+1)%n) for v in range(n)}
    squares = []
    for i in range(1,t+1):
        a,b = (-i)%n,(1-i)%n
        c,d = (q-1)*i+1,(q-1)*i+2
        straight = {e(a,b),e(c,d)}
        crossed = {e(a,c),e(b,d)}
        assert straight <= H and crossed <= D.keys()
        # A face-disjoint batch cannot delete from both choices.
        assert all(faceids[x] & faceids[y] for x in straight for y in crossed)
        squares.append((straight,crossed))
    assert removable <= set.union(*(part for sq in squares for part in sq))
    fixed = H.difference(*(straight for straight,_ in squares))
    count = 0
    for parts in product(*squares):
        assert single_cycle(n, fixed.union(*parts))
        count += 1
    print("ALL disjoint batches protected:",k,t,"removable edges",len(removable),
          "verified spanning cycles",count,flush=True)

# Rebuild the smallest-(alpha, number of b-sets) non-Hamiltonian A(2,7)
# representative printed by the preceding run.
n,F = seed(2,7)
flips = [((40,41),(5,14)),((14,40),(5,39)),((17,18),(14,21)),
         ((5,39),(8,20)),((14,21),(5,37)),((20,21),(8,22)),
         ((38,39),(15,20)),((13,39),(12,18)),((12,18),(10,20)),
         ((9,10),(7,19))]
for old,new in flips:
    D = incidence(F)
    (i,u,v),(j,_,_) = D[old]
    f,g = F[i],F[j]
    assert set(f)&set(g) == {u,v} and new not in D
    a,b = f.index(v),g.index(u)
    f,g = f[a:]+f[:a],g[b:]+g[:b]
    rim = f+g[1:-1]
    h = len(rim)//2
    a = rim.index(new[0])
    p = rim[a:]+rim[:a]
    assert p[h] == new[1]
    # The preceding run may have chosen the opposite naming of the two new
    # faces; later flips are specified by edges, not face indices.
    F[i],F[j] = p[:h+1],p[h:]+p[:1]
D = incidence(F)
G = nx.Graph()
G.add_nodes_from(range(n))
G.add_edges_from(D)
assert nx.check_planarity(G)[0] and all(len(f)==7 for f in F)
def odd_girth():
    best = 2*n+1
    for root in G:
        dist = {(root,0):0}
        queue = deque([(root,0)])
        while queue:
            u,p = queue.popleft()
            if (u,p) == (root,1):
                best = min(best,dist[u,p])
                break
            for v in G[u]:
                key = (v,1-p)
                if key not in dist:
                    dist[key] = dist[u,p]+1
                    queue.append(key)
    return best

# In every admissible L-angulation, paper Lemma 1 with unit costs gives
# |B| <= m/L. Here m/L = 8, and each of 16 odd faces needs a covered edge.
# Exhibit the resulting perfect matching of the faces and a bipartite remainder.
dual = nx.Graph()
for uv,((i,*_),(j,*_)) in D.items():
    dual.add_edge(i,j,primal=uv)
M = nx.max_weight_matching(dual,maxcardinality=True)
assert len(M)*2 == len(F)
B = sorted(dual[i][j]["primal"] for i,j in M)
R = G.copy()
R.remove_edges_from(B)
assert nx.is_bipartite(R)
bestI = ()
for endpoints in product(*B):
    S = R.subgraph(set(R)-set(endpoints))
    I = []
    for cc in nx.connected_components(S):
        col = nx.bipartite.color(S.subgraph(cc))
        I += max(([v for v in cc if col[v]==i] for i in (0,1)), key=len)
    if len(I) > len(bestI):
        bestI = tuple(sorted(I))
assert G.subgraph(bestI).number_of_edges() == 0

# Exact independence polynomial by frontier DP, including all sets newly
# made possible by deletions. The base is greater than every coefficient.
A = [sum(1<<v for v in G[u]) for u in range(n)]
order = [0]+[v for i in range(1,8) for v in [n-i,*range(4*i-3,4*i+1)]]+list(range(29,35))
assert sorted(order) == list(range(n))
future = [0]*(n+1)
for j in reversed(range(n)):
    future[j] = future[j+1] | A[order[j]]
dp = {0:1}
for j,v in enumerate(order):
    nd = defaultdict(int)
    keep = future[j+1]
    for mask,p in dp.items():
        nd[mask & keep] += p
        if not (mask & A[v]):
            nd[(mask | (1<<v)) & keep] += p << (n+1)
    dp = nd
P = dp[0]
coeffs = [(P >> (j*(n+1))) & ((1<<(n+1))-1)
          for j in range((P.bit_length()-1)//(n+1)+1)]
assert coeffs[1] == n and coeffs[2] == n*(n-1)//2-len(D)
print("representative faces",F)
print("n,m,f,odd girth",n,len(D),len(F),odd_girth())
print("edge bipartizer",B,"independent witness",bestI)
print("independence polynomial, low to high",coeffs)

# Check the actual conjectured coloring on this representative as well.
colors = list(combinations(range(1,6),2))
def lit(v,i):
    return 10*v+i+1
with Solver(name="g3") as S:
    for v in G:
        S.add_clause([lit(v,i) for i in range(10)])
        for i,j in combinations(range(10),2):
            S.add_clause([-lit(v,i),-lit(v,j)])
    for u,v in D:
        for i,c in enumerate(colors):
            for j,d in enumerate(colors):
                if set(c)&set(d):
                    S.add_clause([-lit(u,i),-lit(v,j)])
    S.add_clause([lit(0,0)])
    if S.solve():
        model = set(S.get_model())
        phi = [next(c for i,c in enumerate(colors) if lit(v,i) in model) for v in range(n)]
        assert all(not set(phi[u])&set(phi[v]) for u,v in D)
        print("verified (5:2) coloring", " ".join(f"{a}{b}" for a,b in phi))
    else:
        print("no (5:2) coloring; this alone would not decide fractional colorability")
```

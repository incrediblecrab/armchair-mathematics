```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
import numpy as np
from scipy.sparse import csr_matrix
from pysat.solvers import Solver

rim = range(6)
def rim_edge(a, b):
    return (a - b) % 6 in (1, 5)

# Test all induced six-sets using exactly d specified exterior vertices.
# Internal edge masks use lexicographic unordered pairs; cross edges are
# packed one exterior vertex at a time, in increasing rim-subset order.
def exact_d(d, exterior_edges, types):
    m = 6 - d
    ep = list(combinations(range(m, 6), 2))
    rp = list(combinations(range(m), 2))
    bad = defaultdict(set)
    for path in permutations(range(6)):
        if path[0] > path[-1]:
            continue
        pos = {v: i for i, v in enumerate(path)}
        def adj(a, b):
            return abs(pos[a] - pos[b]) == 1
        if sum(int(adj(a,b)) << i for i,(a,b) in enumerate(ep)) != exterior_edges:
            continue
        rm = sum(int(adj(a,b)) << i for i,(a,b) in enumerate(rp))
        cross = sum(int(adj(i,m+j)) << (m*j+i) for j in range(d) for i in range(m))
        bad[rm].add(cross)
    good = np.ones((len(types),)*d, dtype=bool)
    for rr in combinations(rim, m):
        rm = sum(int(rim_edge(rr[a],rr[b])) << i for i,(a,b) in enumerate(rp))
        if rm not in bad:
            continue
        lut = np.ones(1 << (d*m), dtype=bool)
        lut[list(bad[rm])] = False
        proj = np.array([sum(((int(t) >> v) & 1) << i for i,v in enumerate(rr))
                         for t in types], dtype=np.int32)
        cross = 0
        for j in range(d):
            shape = [1]*d
            shape[j] = len(types)
            cross = cross | (proj.reshape(shape) << (j*m))
        good &= lut[cross]
    return good

T = np.arange(1,64)[exact_d(1,0,range(1,64))].tolist()
P = np.array([exact_d(2,e,T) for e in range(2)])
assert len(T) == 51 and np.triu(P[1],1).sum() == 1206
# Distinct exterior vertices a-b-c, with a-c either absent or present.
tri = []
for chord in (0,1):
    g = exact_d(3,5+2*chord,T)
    g &= P[1][:,:,None] & P[1][None,:,:] & P[chord][:,None,:]
    tri.append(g)
tri_any = tri[0] | tri[1]
print("legal ordered three-distinct exterior walks by chord absent/present/either:",
      [int(g.sum()) for g in (*tri,tri_any)])

n = 6 + len(T)
def edge(a,b):
    if a < 6 and b < 6:
        return rim_edge(a,b)
    if a < 6:
        return bool(T[b-6] & (1 << a))
    if b < 6:
        return edge(b,a)
    return bool(P[1,a-6,b-6])

# For a sliding three-position window, the overlap with its successor is
# exactly the last two positions, including whether they were the same vertex.
H = [(a,a,True) for a in range(n)]
H += [(a,b,False) for a in range(n) for b in range(n) if edge(a,b)]
starts = defaultdict(list)
for j,(a,b,same) in enumerate(H):
    starts[a].append(j)
def joint(a,b,c,ab_same,bc_same):
    if ab_same or bc_same or a == c:
        return True  # For equal endpoint labels, actual backtracking realizes the window.
    if min(a,b,c) >= 6:
        return tri_any[a-6,b-6,c-6]
    if b < 6 and min(a,c) >= 6:
        return P[:,a-6,c-6].any()  # The two exteriors need not be adjacent.
    return True  # At most two exterior vertices, tested by one of the history edges.

rows, cols = [], []
for i,(a,b,s) in enumerate(H):
    for j in starts[b]:
        _,c,t = H[j]
        if joint(a,b,c,s,t):
            rows.append(i)
            cols.append(j)
A = csr_matrix((np.ones(len(rows), dtype=np.int16),(rows,cols)),shape=(len(H),len(H)))
C = list(combinations_with_replacement(rim,3))
ci = {c:i for i,c in enumerate(C)}
M = [sorted({ci[tuple(sorted(d))] for d in product(*[
    [(v-1)%6,v,(v+1)%6] for v in c])}) for c in C]
visible = np.array([[v in c or any(edge(u,v) for u in c) for v in range(n)] for c in C])
end = [b for a,b,s in H]
S = ~visible[:,end]
print("history overlap states, directed transitions:",len(H),A.nnz)
h = 1
while True:
    initial = S[:,:n]  # Singleton history padded by repeating the initial position.
    print("survive",h,"cop moves: history states",int(S.sum()),
          "initial states",int(initial.sum()),"initial multiplicities",
          sorted(Counter(map(int,initial.sum(axis=1))).items()))
    replies = (A @ S.T.astype(np.int16)).T > 0
    new = np.array([S[i] & replies[moves].all(axis=0) for i,moves in enumerate(M)])
    if np.array_equal(new,S):
        break
    S = new
    h += 1
print("winning initial triples:", [C[i] for i in range(len(C)) if not S[i,:n].any()])

# Look for a jointly realizable evasion certificate: an exterior clique
# with a safe member for every rim triple. An induced path in this graph
# could use at most two clique vertices, already covered by the pair tests.
small = [i for i,t in enumerate(T) if t.bit_count() <= 3]
clauses = [[i+1 for i in small if not (T[i] & sum(1<<v for v in c))]
           for c in combinations(rim,3)]
clauses += [[-i-1,-j-1] for i,j in combinations(small,2) if not P[1,i,j]]
with Solver(bootstrap_with=clauses) as sol:
    sat = sol.solve()
    print("globally realizable safe exterior clique:",sat)
    if sat:
        model = set(sol.get_model())
        chosen = [T[i] for i in small if i+1 in model]
        for t in chosen[:]:
            test = [u for u in chosen if u != t]
            if all(any(not (u & sum(1<<v for v in c)) for u in test)
                   for c in combinations(rim,3)):
                chosen = test
        print("clique masks in hex:",[hex(t) for t in chosen])
```

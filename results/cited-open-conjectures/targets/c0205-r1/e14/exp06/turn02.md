```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx

seed = [394,457,56,387,97,22,52,84,100]
cases = [
    ([], (0,1,2), (0,2,4), (1,7,3,8,0,2,4,6,5)),
    ([(0,0)], (0,1,3), (0,1,3), (7,0,3,8,4,1,2,6,5)),
    ([(0,0),(1,6)], (0,2,4), (0,4,6), (1,7,3,8,0,2,4,6,5)),
]
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def build(case, links):
    deleted,O,I,m = case
    B = [r | (1<<i) for i,r in enumerate(seed)]
    for i,j in deleted:
        B[i] ^= 1<<j
    assert sorted(m) == list(range(9)) and all(B[i]>>j&1 for i,j in enumerate(m))
    inv = [m.index(j) for j in range(9)]
    block = [sum(1<<inv[j] for j in bits(r) if j != m[i]) for i,r in enumerate(B)]
    A = [r<<(9*t) for t in range(3) for r in block]
    for t,link in enumerate(links):
        for i,j in zip(O,link):
            A[9*t+i] |= 1<<(9*((t+1)%3) + inv[j])
    assert not any(r>>i&1 for i,r in enumerate(A))
    return A

def transpose(A):
    T = [0]*len(A)
    for i,r in enumerate(A):
        for j in bits(r):
            T[j] |= 1<<i
    return T

full = (1<<27)-1
survivors = [full ^ sum(1<<i for i in S)
             for d in range(3) for S in combinations(range(27),d)]
assert len(survivors) == 379

def reach(A, start, keep):
    seen = todo = start
    while todo:
        b = todo & -todo
        add = A[b.bit_length()-1] & keep & ~seen
        todo = (todo ^ b) | add
        seen |= add
    return seen

def strong_count(A):
    T = transpose(A)
    return sum(reach(A,s&-s,s) == s and reach(T,s&-s,s) == s for s in survivors)

def classify(A):
    assert strong_count(A) == 379
    T = transpose(A)
    deg = [(r.bit_count(),c.bit_count()) for r,c in zip(A,T)]
    assert all(min(p)>=3 and p!=(3,3) for p in deg)
    heavy, critical, removable = set(), {}, set()
    for u,r in enumerate(A):
        for v in bits(r):
            e = (u,v)
            if deg[u][0]>3 and deg[v][1]>3:
                heavy.add(e)
            ends = (1<<u)|(1<<v)
            A[u] ^= 1<<v
            for s in survivors:
                if s&ends == ends and not (reach(A,1<<u,s)>>v&1):
                    critical[e] = tuple(bits(full^s))
                    break
            else:
                removable.add(e)
            A[u] ^= 1<<v
    assert removable <= heavy
    return deg,heavy,critical,removable

for d,case in enumerate(cases):
    A = build(case, (case[2],)*3)
    deg,H,K,R = classify(A)
    print("deletions",d,"sorted-order links; all 379 pass; arcs",sum(map(int.bit_count,A)),
          "degree pairs (out,in)",sorted(Counter(deg).items()),
          "critical heavy / heavy",(len(H & K.keys()),len(H)),"removable",len(R))
    print("removable with tail in block 0",sorted(e for e in R if e[0]<9),flush=True)

case = cases[2]
A = build(case,(case[2],)*3)
u,v = 2,5
assert A[u]>>v&1
G = nx.DiGraph()
G.add_nodes_from(range(27))
G.add_edges_from((i,j) for i,r in enumerate(A) for j in bits(r) if (i,j)!=(u,v))
paths = list(nx.node_disjoint_paths(G,u,v))[:3]
assert len(paths)==3 and len(set(x for p in paths for x in p[1:-1]))==sum(len(p)-2 for p in paths)
print("sorted-order example masks",A)
print("three bypasses of 2->5",paths,flush=True)

counts = Counter()
for links in product(permutations(case[2]), repeat=3):
    A = build(case,links)
    base = strong_count(A)
    A[u] ^= 1<<v
    counts[base,strong_count(A)] += 1
print("all independent link bijections, (#passing S before, #passing S after deleting 2->5):",
      sorted(counts.items()))
```

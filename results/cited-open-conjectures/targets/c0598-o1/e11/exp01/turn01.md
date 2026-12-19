```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import networkx as nx
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def experiment(m):
    # Mark the star centered at 01, with leaves 23,24,34.
    # m=1 is the seed; m=4 puts a common rooted C4 at each possible reply.
    pairs = list(combinations(range(5), 2))
    n = len(pairs) * m
    V = (1 << n) - 1
    A = [0] * n
    for i, j in combinations(range(n), 2):
        a, b = i // m, j // m
        if (not set(pairs[a]).intersection(pairs[b]) or
            (m == 4 and a == b and (i-j) % 4 in (1, 3))):
            A[i] |= 1 << j
            A[j] |= 1 << i
    N = [a | 1 << i for i, a in enumerate(A)]
    D = [m*pairs.index(p) for p in [(0,1),(2,3),(2,4),(3,4)]]
    union = lambda T: __import__('functools').reduce(int.__or__, (N[t] for t in T), 0)
    assert union(D) == V
    counts = [0]*7
    holes6 = dom6 = 0
    def dfs(first,last,depth,available,covered):
        nonlocal holes6, dom6
        counts[depth] += 1
        if depth == 5:
            # A closing vertex may touch first and last, but no internal vertex.
            return
        for v in bits(A[last] & available):
            dfs(first,v,depth+1,available & ~N[last],covered | N[v])
    # Count P1,...,P6 and C6 separately; do not identify a path with its reverse.
    def paths(last,d,avail):
        counts[d] += 1
        if d < 6:
            for v in bits(A[last] & avail):
                paths(v,d+1,avail & ~N[last])
    def rims(first,last,d,avail,covered):
        nonlocal holes6,dom6
        if d == 5:
            ends = A[last] & avail & A[first]
            holes6 += ends.bit_count()
            dom6 += sum((covered | N[v]) == V for v in bits(ends))
        else:
            for v in bits(A[last] & avail & ~A[first]):
                rims(first,v,d+1,avail & ~N[last],covered | N[v])
    for i in range(n):
        paths(i,1,V ^ (1<<i))
        for j in bits(A[i]):
            rims(i,j,2,V & ~(1<<i) & ~(1<<j),N[i] | N[j])
    assert holes6 % 12 == dom6 % 12 == 0
    paw = 0
    for T in combinations(range(n),4):
        if union(T) == V:
            mask = sum(1<<i for i in T)
            paw += sorted((A[i]&mask).bit_count() for i in T) == [1,2,2,3]

    # H[a,b] marks every vertex in a nonchordal component outside both guards.
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from((i,j) for i in range(n) for j in bits(A[i]) if j>i)
    H = np.zeros((n,n),dtype=np.uint64)
    for a,b in combinations_with_replacement(range(n),2):
        R = G.subgraph(list(bits(V & ~(N[a]|N[b]))))
        h = sum(1<<v for T in nx.connected_components(R)
                if not nx.is_chordal(R.subgraph(T)) for v in T)
        H[a,b] = H[b,a] = h
    nb = np.array(N,dtype=np.uint64)
    safe = np.uint64(V) ^ (nb[:,None,None] | nb[None,:,None] | nb[None,None,:])
    rooted = safe & H[:,:,None] & H[:,None,:] & H[None,:,:]
    tri = tuple(np.array(list(combinations_with_replacement(range(n),3))).T)
    marked = [tuple(D[:i]+D[i+1:]) for i in range(4)]
    def stats(x):
        return (sum(int(z).bit_count() for z in x[tri]),int(np.count_nonzero(x[tri])),
                [int(x[t]).bit_count() for t in marked])
    def step(x):
        # Robber has one common reply for all three guard tests. Each cop may pass.
        w = np.zeros_like(x)
        for i in range(n):
            np.bitwise_or(w,nb[i],out=w,where=(x & np.uint64(1<<i)) != 0)
        for axis in range(3):
            y = np.moveaxis(w,axis,0)
            w = np.moveaxis(np.stack([np.bitwise_and.reduce(y[list(bits(s))],axis=0)
                                      for s in N]),0,axis)
        return safe & w
    x = safe
    hist = [stats(x)]
    while True:
        y = step(x)
        if np.array_equal(y,x):
            break
        x = y
        hist.append(stats(x))
    print("m,n,D,edges,oriented_path_counts,C6,domC6,domPaw:",
          m,n,D,G.number_of_edges(),counts[1:],holes6//12,dom6//12,paw)
    print("states,nonempty_cop_multisets,private_starts_by_omitted_vertex:")
    print("all_three_root_tests",stats(rooted),"after_one_unrestricted_move",stats(step(rooted)))
    print("unrestricted_fixed_point",hist,flush=True)

for m in (1,4):
    experiment(m)
```

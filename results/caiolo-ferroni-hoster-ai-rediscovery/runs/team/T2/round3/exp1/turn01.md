```python
from collections import defaultdict, deque
from itertools import combinations
from math import comb, perm
import networkx as nx
import numpy as np
from scipy.sparse import csr_matrix

def cubic_types(n):
    # Traverse two-edge switches, allowing disconnected intermediate graphs.
    buckets, queue, connected = defaultdict(list), deque(), []
    def insert(G):
        A = nx.to_numpy_array(G, nodelist=range(n), dtype=np.int64)
        P = A @ A
        diagonals = []
        for _ in range(3, 11):
            P = P @ A
            diagonals.append(P.diagonal().tolist())
        colors = list(zip(*diagonals))
        key = tuple(sorted(colors))
        nx.set_node_attributes(G, dict(enumerate(colors)), "color")
        if any(nx.is_isomorphic(G, H, node_match=lambda x,y: x["color"] == y["color"])
               for H in buckets[key]):
            return
        buckets[key].append(G)
        queue.append(G)
        if nx.is_connected(G):
            connected.append(G)

    insert(nx.circular_ladder_graph(n // 2))
    while queue:
        G = queue.popleft()
        for (u,v),(s,t) in combinations(G.edges(), 2):
            if len({u,v,s,t}) != 4:
                continue
            for a,b in ((s,t),(t,s)):
                if G.has_edge(u,a) or G.has_edge(v,b):
                    continue
                H = G.copy()
                H.remove_edges_from(((u,v),(s,t)))
                H.add_edges_from(((u,a),(v,b)))
                insert(H)
    assert len(connected) == {10:19, 12:85}[n]
    return connected

def lattice(G):
    n = len(G)
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    m = len(edges)
    r = m - n + 1
    full = (1 << m) - 1
    index = {e:i for i,e in enumerate(edges)}
    space = [0]
    for cycle in nx.cycle_basis(G):
        mask = sum(1 << index[tuple(sorted((u,v)))]
                   for u,v in zip(cycle, cycle[1:] + cycle[:1]))
        space += [s ^ mask for s in space]
    assert len(set(space)) == 1 << r

    # core[D] is the union of ALL cycle-space supports contained in D.
    core = np.zeros(1 << m, dtype=np.int32)
    core[space] = space
    for i in range(m):
        step = 1 << i
        view = core.reshape(-1, 2 * step)
        view[:,step:] |= view[:,:step]
    fixed = np.flatnonzero(core == np.arange(1 << m, dtype=np.int32)).tolist()
    groups = [[] for _ in range(r+1)]
    for D in fixed:
        parent = list(range(n))
        def find(v):
            while parent[v] != v:
                v = parent[v]
            return v
        count = n
        todo = D
        while todo:
            bit = todo & -todo
            todo ^= bit
            u,v = edges[bit.bit_length()-1]
            u,v = find(u),find(v)
            if u != v:
                parent[u] = v
                count -= 1
        F = full ^ D
        groups[F.bit_count() + 1 - count].append(F)
    assert groups[0] == [0] and groups[r] == [full]
    return edges, r, fixed, core, groups

def gamma_by_labels(m, r, fixed, core):
    full = (1 << m) - 1
    # Pack ascent-count coefficients. Each label sequence determines its chain.
    B = 1 << 40
    assert perm(m,r) < B
    states = {full:{1 << m:[1,0]}}
    for D in reversed(fixed[1:]):
        old = states.pop(D)
        todo = D
        while todo:
            label = todo & -todo
            C = int(core[D ^ label])
            added = D ^ C
            assert added & -added == label
            todo &= C  # All edges of this cover have the same closure.
            desc = asc = 0
            for prev,(d,a) in old.items():
                if prev > label:
                    desc += d+a
                elif prev < label and C != 0:
                    asc += d
            dest = states.setdefault(C, {}).setdefault(label, [0,0])
            dest[0] += desc
            dest[1] += B*asc
    assert set(states) == {0}
    p = sum(d+a for d,a in states[0].values())
    g = []
    for _ in range((r-1)//2+1):
        p,c = divmod(p,B)
        g.append(c)
    assert p == 0
    return tuple(g)

def chow_by_subflats(groups):
    # Independent coefficient computation: Propositions 4.6 and 4.7.
    ranks = [np.array(row, dtype=np.int32) for row in groups]
    r = len(ranks)-1
    P = [np.ones((1,1), dtype=np.int64)]
    for k in range(1,r+1):
        upper = ranks[k]
        bound = sum((k-j+1)*len(ranks[j])*int(np.abs(P[j]).max())
                    for j in range(k))
        assert bound < (1 << 62)
        out = np.zeros((len(upper), k+1), dtype=np.int64)
        for j in range(k):
            lower = ranks[j]
            inc = csr_matrix((upper[:,None] & lower) == lower, dtype=np.int64)
            sums = inc @ P[j]
            if (k-j) % 2 == 0:
                sums = -sums
            for i in range(k-j+1):
                out[:,i:i+j+1] += sums
        P.append(out)
    H = [0]*(r+1)
    for j in range(r+1):
        assert len(ranks[j])*int(np.abs(P[j]).max()) < (1 << 62)
        for i,c in enumerate(P[j].sum(axis=0).tolist()):
            H[i+r-j] += (-1)**(r-j)*c
    assert H.pop() == 0
    return tuple(H)

def discriminant(g):
    if len(g) == 3:
        c,b,a = g
        return b*b-4*a*c
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def scaled_cut(g, num, den):
    return sum(c*num**i*den**(len(g)-1-i) for i,c in enumerate(g))

for n in (10,12):
    graphs = cubic_types(n)
    three = [G for G in graphs if nx.node_connectivity(G) >= 3]
    target = [G for G in three if not nx.check_planarity(G)[0]]
    print("order, connected, 3-connected, target:", n,len(graphs),len(three),len(target),
          flush=True)
    records = []
    for G in target:
        edges,r,fixed,core,groups = lattice(G)
        g = gamma_by_labels(len(edges),r,fixed,core)
        H = chow_by_subflats(groups)
        expanded = [0]*r
        for i,c in enumerate(g):
            for j in range(r-2*i):
                expanded[i+j] += c*comb(r-1-2*i,j)
        assert tuple(expanded) == H, (edges,g,H,expanded)
        delta = discriminant(g)
        assert min(g) > 0
        record = (delta,g,H,edges,tuple(map(len,groups)))
        records.append(record)
        if delta <= 0 or (n == 10 and nx.is_isomorphic(G,nx.petersen_graph())):
            print("nonpositive discriminant or Petersen:", record, flush=True)
    print("distinct gamma vectors:", len({q[1] for q in records}))
    print("discriminant range:", min(q[0] for q in records),max(q[0] for q in records))
    print("minimum record (disc,g,H,edges,flat counts):", min(records))
    cuts = [(-1,4)] if n == 10 else [(-1,1),(-1,8)]
    for num,den in cuts:
        vals = [scaled_cut(q[1],num,den) for q in records]
        print("cut, denominator-scaled value range:", (num,den), min(vals),max(vals))
    print("coefficient ranges:", [(min(col),max(col)) for col in zip(*(q[1] for q in records))],
          flush=True)
```

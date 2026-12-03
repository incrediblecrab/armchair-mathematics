```python
from itertools import combinations, islice
from collections import Counter
from math import comb
import networkx as nx
import numpy as np

seeds = [
    (24, 10, b"W???????AgIoVoVwI]?Voi^Ak?d?Hd~_A_Do~{?F~_?^}??"),
    (26, 11, b"Y??????A_]?C?KJ_cm?@_?gBOI~n?E_iR@TG~PeFyK?^wo?~w??~w???"),
]

def walk_edges(ell):
    w = [t//2 if t % 2 == 0 else ell-1-t//2 for t in range(ell)]
    return list(zip(w, w[1:]))

def matching_obstruction(ell):
    # Does K_(ell+1) minus two disjoint red edges always contain a blue AP_ell?
    # Exhaust every placement of the four endpoints and every increasing ell-tuple.
    edges = walk_edges(ell)
    tuples = list(combinations(range(ell+1), ell))
    paths = [{tuple(sorted((t[i], t[j]))) for i, j in edges} for t in tuples]
    counts = Counter()
    for a,b,c,d in combinations(range(ell+1), 4):
        for x,y in [((a,b),(c,d)), ((a,c),(b,d)), ((a,d),(b,c))]:
            counts[sum(x not in p and y not in p for p in paths)] += 1
    assert sum(counts.values()) == 3*comb(ell+1,4)
    return dict(sorted(counts.items()))

def obstruction_masks(G, ell):
    B = nx.complement(G)
    def clique_masks(H, s):
        return {sum(1 << x for x in S) for C in nx.find_cliques(H) if len(C) >= s
                for S in combinations(C,s)}
    cliques = clique_masks(B, ell)
    almost = set()
    for a,b,c,d in combinations(G,4):
        F = (a,b,c,d)
        if not all(sum(G.has_edge(x,y) for y in F) == 1 for x in F):
            continue
        common = set(B[a]).intersection(B[b], B[c], B[d])
        if len(common) >= ell-3:
            mask = sum(1 << x for x in F)
            almost.update(mask | m for m in clique_masks(B.subgraph(common), ell-3))
    return cliques, almost

def orders(n):
    p = tuple(range(n))
    yield None, p
    for a,b,c in combinations(range(n+1),3):
        yield (a,b,c), p[:a]+p[b:c]+p[a:b]+p[c:]

def ap_counts(red, perms, ell):
    p = np.asarray(perms)
    blue = np.triu(~red[p[:,:,None], p[:,None,:]], k=1)
    x = blue.astype(np.int32)
    for t in range(3,ell+1):
        if (ell-t) % 2 == 0:
            s = np.cumsum(x[:,::-1,:], axis=1, dtype=np.int32)[:,::-1,:]
        else:
            s = np.cumsum(x, axis=2, dtype=np.int32)
        x = (s-x)*blue
    return x.sum(axis=(1,2), dtype=np.int64)

for n,ell,g6 in seeds:
    G = nx.from_graph6_bytes(g6)
    assert len(G) == n and not any(nx.triangles(G).values())
    red = nx.to_numpy_array(G, nodelist=range(n), dtype=bool)
    histogram = matching_obstruction(ell)
    cliques, almost = obstruction_masks(G, ell)
    cf = [sum(not (m>>v & 1) for m in cliques) for v in range(n)]
    af = [sum(not (m>>v & 1) for m in almost) for v in range(n)]
    print(dict(n=n, ell=ell, two_disjoint_red_edges_AP_histogram=histogram,
               surviving_blue_ell_cliques=cf, surviving_two_edge_obstructions=af,
               deletions_not_ruled_out_in_every_order=[
                   v for v in range(n) if cf[v]==0 and (min(histogram)==0 or af[v]==0)]),
          flush=True)

    it = orders(n)
    minimum = peak = None
    tested = zero = 0
    best_by_delete = [10**9]*n
    while batch := list(islice(it,16)):
        children = [p[:i]+p[i+1:] for _,p in batch for i in range(n)]
        deleted = [v for _,p in batch for v in p]
        counts = ap_counts(red, children, ell)
        assert all(c >= cf[d] and (not af[d] or c >= min(histogram))
                   for c,d in zip(counts,deleted))
        if not tested:
            print(dict(n=n, no_swap_AP_by_deletion=counts[:n].tolist()), flush=True)
        for c,d in zip(counts,deleted):
            best_by_delete[d] = min(best_by_delete[d], int(c))
        idx = int(counts.argmin())
        if minimum is None or counts[idx] < minimum:
            minimum = int(counts[idx])
            best = (batch[idx//n][0], deleted[idx], children[idx])
        m = int(counts.max())
        peak = m if peak is None else max(peak,m)
        tested += len(counts)
        zero += int((counts==0).sum())
    assert tested == n*(1+comb(n+1,3))
    cuts,d,p = best
    A = red[np.ix_(p,p)].tolist()
    E = walk_edges(ell)
    triangles = sum(A[i][j] and A[i][k] and A[j][k]
                    for i,j,k in combinations(range(n-1),3))
    paths = sum(all(not A[t[i]][t[j]] for i,j in E)
                for t in combinations(range(n-1),ell))
    assert (triangles,paths)==(0,minimum)
    print(dict(n=n, ell=ell, source="clique-filtered regenerated seed, not published",
               order_deletion_pairs=tested, zeros=zero, range=(minimum,peak),
               minimum_AP_by_original_deleted_label=best_by_delete,
               best_swap_cuts=cuts, deleted_original_label=d,
               red_rows_hex_bit_j_is_column_j=[
                   format(sum(int(x)<<j for j,x in enumerate(row)), "x") for row in A],
               independent_increasing_tuple_counts=(triangles,paths)), flush=True)
```

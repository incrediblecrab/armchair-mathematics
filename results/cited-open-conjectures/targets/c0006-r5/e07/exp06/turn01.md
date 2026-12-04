```python
import itertools as it
import json
import shutil
import tempfile
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx

work = Path(tempfile.mkdtemp(prefix="mc3-ap-reconstruct-"))
cores = []
buckets = defaultdict(list)
stats = Counter()

# Contract twins in X in the full red graph. Each side vertex then has
# a mask on the resulting r classes. Enumerate supports before weights.
for r in (1, 2, 3):
    for X in nx.graph_atlas_g():
        if len(X) != r or any(nx.triangles(X).values()):
            continue
        xm = [sum(1 << j for j in X[i]) for i in range(r)]
        masks = [s for s in range(1, 1 << r)
                 if all(not (s >> i & 1 and s & xm[i]) for i in range(r))]
        supports = [(0,) + tuple(masks[i] for i in range(len(masks)) if h >> i & 1)
                    for h in range(1 << len(masks))]
        for ia, A in enumerate(supports):
            if not all(any(s >> i & 1 for s in A) for i in range(r)):
                continue
            # A missing X--B edge must already have a witness in X or A.
            allowed = {t for t in (0, *masks)
                       if all((t >> i & 1) or (t & xm[i]) or
                              any((s >> i & 1) and not (s & t) for s in A)
                              for i in range(r))}
            for B in supports[ia:]:
                if not allowed.issuperset(B):
                    continue
                na, nb = len(A), len(B)
                v = r + na + nb
                g = xm[:] + [0] * (na + nb)
                def link(i, j):
                    g[i] |= 1 << j
                    g[j] |= 1 << i
                for off, side in ((r, A), (r + na, B)):
                    for j, s in enumerate(side, off):
                        for i in range(r):
                            if s >> i & 1:
                                link(i, j)
                for i, s in enumerate(A, r):
                    for j, t in enumerate(B, r + na):
                        if not s & t:
                            link(i, j)
                if len(set(g)) != v:
                    continue
                if any(not (g[i] >> j & 1 or g[i] & g[j])
                       for i in range(v) for j in range(i)):
                    continue
                stats[r, "saturated_support_pairs"] += 1
                H = nx.Graph()
                H.add_nodes_from(range(v))
                H.add_edges_from((i,j) for i in range(v) for j in range(i) if g[i] >> j & 1)
                key = (v, tuple(sorted(map(int.bit_count, g))),
                       nx.weisfeiler_lehman_graph_hash(H))
                if any(nx.is_isomorphic(H, old) for old in buckets[key]):
                    continue
                buckets[key].append(H)
                cores.append(g)
                stats[r, "new_unrooted_cores"] += 1

targets = []
for n, ell in ((27,12), (29,13), (30,13)):
    D = ell - 1
    E = (n-ell+2)*(n-ell+1)//2
    pairs = [(a,b,n-a-b) for a in range(1,D+1) for b in range(a,D+1)
             if n*(a+b) >= 4*E]
    targets.append([n,ell,E,pairs])
print("workspace:", work, "C++ compiler:", shutil.which("g++") or shutil.which("clang++"))
print("target (N,ell,min_red_edges,[a,b,|X|]):", targets)
print("support enumeration:", sorted(stats.items()))
print("unweighted cores by vertex count:", sorted(Counter(map(len,cores)).items()))
(work/"cores.json").write_text(json.dumps(cores))
(work/"targets.json").write_text(json.dumps(targets))
```

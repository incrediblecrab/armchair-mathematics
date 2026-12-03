```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from time import monotonic
import networkx as nx

# Test whether small U can cause a parity miss even with an arbitrarily large
# frame. All four fillings consist of the same uncovered U and guarded K4s.
# Work with one connected component H of G[U]. Exterior degrees are capped at 3.
#
# Choose S in H whose colors will be assigned last. Delete S, but first use
# each s as a planar star to join up to three chosen neighbors outside S
# pairwise. The stars use no S-S edge. Four-color the resulting planar graph.
# Every guard and covered corner is already satisfied in a retained K4.
# For s in S we now know min(3, |N(s)-S|) distinct retained neighbor colors.
# For v in H-S we use guaranteed colors on its retained neighbors. In
# particular N(v) has a spanning path in the original simple-boundary disk,
# so after h deletions, > h+1 retained neighbors guarantee a retained edge.
# Finally test EVERY assignment of palettes of these guaranteed sizes for a
# simultaneous coloring of S. This is sufficient, not necessary.

def mask_vertices(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

@lru_cache(None)
def options(s, helpers, b, t):
    palettes = [sum(1 << c for c in p) for p in combinations(range(4), b)]
    out = [0]*len(palettes)
    slots = list(mask_vertices(helpers))
    for i in range(4**s):
        seen = 0
        for j in slots:
            seen |= 1 << ((i >> (2*j)) & 3)
        for k,p in enumerate(palettes):
            if (seen | p).bit_count() >= t:
                out[k] |= 1 << i
    return tuple(dict.fromkeys(out))

@lru_cache(None)
def universal(s, rows):
    if not rows:
        return True
    opts = [options(s,*row) for row in rows]
    if any(0 in a for a in opts):
        return False
    # The first palette may be fixed up to simultaneous color permutation.
    opts.sort(key=lambda a: (min(x.bit_count() for x in a), -len(a)))
    states = {opts[0][0]}
    for a in opts[1:]:
        states = {m & q for m in states for q in a}
        if 0 in states:
            return False
    return True

def prep(adj):
    n = len(adj)
    V = (1 << n)-1
    choices = []
    for S in sorted(range(1 << n),key=lambda m: -m.bit_count()):
        pos = {v:i for i,v in enumerate(mask_vertices(S))}
        data = []
        for v,N in enumerate(adj):
            H = N & S
            R = N & (V ^ S)
            slots = sum(1 << pos[w] for w in mask_vertices(H))
            clique = int(bool(R))
            for w in mask_vertices(R):
                ns = R & adj[w]
                if ns:
                    clique = max(clique,2)
                    if any(ns & adj[z] for z in mask_vertices(ns)):
                        clique = 3
                        break
            data.append((bool(S >> v & 1), slots, H.bit_count(), R.bit_count(), clique))
        choices.append((S.bit_count(),data))
    return choices

def certify(adj, ext, choices):
    targets = [min(3,d.bit_count()+e) for d,e in zip(adj,ext)]
    for s,data in choices:
        rows = []
        for (removed,slots,h,r,clique),e,t in zip(data,ext,targets):
            retained = r+e
            if removed:
                b = min(3,retained)
            else:
                b = max(clique,int(retained>0),2*int(retained>h+1))
            if b >= t:
                continue
            if b+h < t:
                break
            rows.append((slots,b,t))
        else:
            if universal(s,tuple(sorted(rows))):
                return s
    return None

def main():
    start = monotonic()
    atlas = nx.graph_atlas_g()
    for n in range(1,6):
        totals,chosen,fail_graphs = Counter(),Counter(),Counter()
        examples = []
        for H in atlas:
            if len(H)!=n or not nx.is_connected(H) or not nx.check_planarity(H)[0]:
                continue
            adj = tuple(sum(1<<w for w in H[v]) for v in range(n))
            choices = prep(adj)
            totals["connected_shapes"] += 1
            es = tuple(sorted(tuple(sorted(e)) for e in H.edges))
            for ext in product(range(4),repeat=n):
                if any(N.bit_count()+e<2 for N,e in zip(adj,ext)):
                    continue
                # A nontrivial proper component with just one attachment vertex
                # would give a cutvertex in the base triangulated disk.
                if n>1 and sum(e>0 for e in ext)<2:
                    continue
                totals["profiles"] += 1
                s = certify(adj,ext,choices)
                if s is None:
                    totals["unresolved"] += 1
                    fail_graphs[es] += 1
                    if len(examples)<4:
                        examples.append((es,ext))
                else:
                    totals["universally_extendible"] += 1
                    chosen[s] += 1
        print("component size",n,dict(totals),"late vertices used",sorted(chosen.items()),
              "unresolved by shape",list(fail_graphs.items()),"examples",examples,
              "elapsed",round(monotonic()-start,1),flush=True)
main()
```

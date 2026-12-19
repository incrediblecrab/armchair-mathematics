```python
import itertools
import json
import tempfile
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx

work = Path(tempfile.mkdtemp(prefix="k3n15-five-"))
trees = defaultdict(list)

def rooted(g, colors, u, parent=None):
    return colors[u] + "(" + "".join(sorted(
        rooted(g, colors, v, u) for v in g[u] if v != parent
    )) + ")"

for m in range(1, 15):
    seen = set()
    for g in ([nx.empty_graph(1)] if m == 1 else nx.nonisomorphic_trees(m)):
        first = next(iter(g))
        dist = nx.single_source_shortest_path_length(g, first)
        centers = nx.center(g)
        for flip in (0, 1):
            c = {v: "PQ"[(dist[v] + flip) % 2] for v in g}
            p = sum(t == "P" for t in c.values())
            if p > 7 or m - p > 8:
                continue
            key = min(rooted(g, c, u) for u in centers)
            if key not in seen:
                seen.add(key)
                trees[m, p].append((g, c))

def size_domains(edges, exc):
    inc = [[] for _ in range(15)]
    for j, (u, v) in enumerate(edges):
        inc[u].append(j)
        inc[v].append(j)
    # x[j]=|X_j|, |Y_j|=13-x[j]. Two is the absolute shore minimum.
    # A heavy-degree-one tail has three ordinary Q outneighbors. If
    # |X|=2, a second Q must lie in X, but it can reach only three
    # other vertices in X union S. The head-side argument is dual.
    lo = [2 + (len(inc[u]) == 1) for u, v in edges]
    hi = [13 - max(2 + (len(inc[v]) == 1), 2 + (v == exc))
          for u, v in edges]
    while True:
        old = lo[:], hi[:]
        for w, js in enumerate(inc):
            # Other ordinary neighbors of w and w itself are unavailable
            # to the disjoint shores at w (Lemma 2.1).
            cap = 14 - (4 + (w == exc)) + len(js)
            if w < 7:
                slack = cap - sum(lo[j] for j in js)
                if slack < 0:
                    return None
                for j in js:
                    hi[j] = min(hi[j], lo[j] + slack)
            else:
                slack = cap - sum(13 - hi[j] for j in js)
                if slack < 0:
                    return None
                for j in js:
                    lo[j] = max(lo[j], hi[j] - slack)
        if any(a > b for a, b in zip(lo, hi)):
            return None
        if (lo, hi) == old:
            return list(zip(lo, hi))

stats = Counter()
splits = Counter()
cases = []
for m in range(1, 8):
    for p in range(m + 1):
        for (g, c), (h, d) in itertools.product(trees[m, p], trees[15-m, 7-p]):
            fid = stats["all_forests"]
            stats["all_forests"] += 1
            components = [(g, c), (h, d)]
            leaf_ok = all(len(t) == 1 or len(t) + sum(t.degree(v) == 1 for v in t) <= 11
                          for t, _ in components)
            part_ok = all(max(Counter(col.values()).values()) <= 5 for _, col in components)
            stats["component_size_pass"] += leaf_ok and part_ok
            np_, nq = 0, 7
            edges, reps, orbit_sizes = [], [], []
            for t, col in components:
                ids = {}
                orbits = defaultdict(list)
                for v in sorted(t):
                    if col[v] == "P":
                        ids[v] = np_
                        np_ += 1
                        orbits[rooted(t, col, v)].append(ids[v])
                    else:
                        ids[v] = nq
                        nq += 1
                for orbit in orbits.values():
                    reps.append(orbit[0])
                    orbit_sizes.append(len(orbit))
                for u, v in t.edges:
                    if col[u] == "P":
                        u, v = v, u
                    edges.append((ids[u], ids[v]))
            edges.sort()
            assert (np_, nq, len(edges), sum(orbit_sizes)) == (7, 15, 13, 7)
            stats["all_marked_orbits"] += len(reps)
            marked = []
            for exc, multiplicity in zip(reps, orbit_sizes):
                # Apply the independently derived packing test even to
                # forests outside the component-size sieve, to audit it.
                bounds = size_domains(edges, exc)
                if bounds is not None:
                    stats["packing_pass_outside_component_sieve"] += not (leaf_ok and part_ok)
                    marked.append([exc, multiplicity, bounds])
            if marked and leaf_ok and part_ok:
                cases.append(dict(fid=fid, edges=edges, marked=marked))
                stats["surviving_forests"] += 1
                stats["surviving_marked_orbits"] += len(marked)
                stats["surviving_marked_positions"] += sum(a[1] for a in marked)
                splits[tuple(sorted((m-p, 8-(m-p))))] += 1

path = work / "cases.json"
path.write_text(json.dumps(cases, separators=(",", ":")))
print("cases_file:", path)
print("coverage:", dict(stats))
print("surviving Q splits:", sorted(splits.items()))
print("forest enumeration matches 5,388:", stats["all_forests"] == 5388)
```

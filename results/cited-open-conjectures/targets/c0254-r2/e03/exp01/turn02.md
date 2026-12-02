```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import gzip, json, shutil, tempfile
import networkx as nx

def canonical(n, edges):
    return min(tuple(sorted(tuple(sorted((p[u], p[v]))) for u, v in edges))
               for p in permutations(range(n)))

def matchings(G, need):
    if not need:
        yield ()
        return
    u = min(need)
    for v in G[u]:
        if v in need:
            for tail in matchings(G, need - {u, v}):
                yield ((u, v),) + tail

kernels = {(2, ((0, 1),) * 3)}
for G in nx.graph_atlas_g():
    n = len(G)
    if n not in (4, 6) or not nx.is_connected(G):
        continue
    if not all(d in (2, 3) for _, d in G.degree()):
        continue
    for extra in matchings(G, {v for v, d in G.degree() if d == 2}):
        E = list(G.edges()) + list(extra)
        H = nx.MultiGraph(E)
        if not list(nx.bridges(H)):
            kernels.add((n, canonical(n, E)))

def actions(n, E):
    groups = defaultdict(list)
    for i, e in enumerate(E):
        groups[e].append(i)
    for p in permutations(range(n)):
        images = [tuple(sorted((p[u], p[v]))) for u, v in E]
        if Counter(images) != Counter(E):
            continue
        rev = tuple(p[u] > p[v] for u, v in E)
        for choices in product(*(permutations(groups[images[src[0]]])
                                 for src in groups.values())):
            dst = [None] * len(E)
            for src, targets in zip(groups.values(), choices):
                for i, j in zip(src, targets):
                    dst[i] = j
            inv = tuple(sorted(range(len(E)), key=dst.__getitem__))
            yield tuple(dst), rev, inv

folder = Path(tempfile.mkdtemp(prefix="rootblocks-", dir="."))
print("Workspace:", str(folder), "native compiler:", shutil.which("g++") or shutil.which("clang++"))
print("Each rooted shape will test all 2^(t-1) decorations; t includes the root.")
for kid, (n, E) in enumerate(sorted(kernels)):
    acts = list(actions(n, E))
    e = len(E)
    parallel = [(i, j) for i, j in combinations(range(e), 2) if E[i] == E[j]]
    unrooted = rooted = words = raw_words = 0
    with gzip.open(folder / f"k{kid}.jsonl.gz", "wt") as out:
        print(json.dumps([n, E]), file=out)
        for t in range(1, 10):
            seen = set()
            raw_shapes = 0
            weighted_roots = 0
            for slots in combinations_with_replacement(range(e), t):
                L = [0] * e
                for i in slots:
                    L[i] += 1
                if any(L[i] == L[j] == 0 for i, j in parallel):
                    continue
                raw_shapes += 1
                L = tuple(L)
                if L in seen:
                    continue
                orbit, stab = set(), []
                for dst, rev, inv in acts:
                    image = tuple(L[i] for i in inv)
                    orbit.add(image)
                    if image == L:
                        stab.append((dst, rev))
                seen.update(orbit)
                assert len(orbit) * len(stab) == len(acts)
                unrooted += 1
                base = [n + sum(L[:i]) for i in range(e)]
                claimed, roots = set(), []
                for i, length in enumerate(L):
                    for j in range(length):
                        v = base[i] + j
                        if v in claimed:
                            continue
                        eq = {base[dst[i]] + (length-1-j if rev[i] else j)
                              for dst, rev in stab}
                        claimed.update(eq)
                        weight = len(orbit) * len(eq)
                        roots.append((v, weight))
                        weighted_roots += weight
                assert len(claimed) == t
                rooted += len(roots)
                words += len(roots) << (t-1)
                print(json.dumps([L, roots], separators=(",", ":")), file=out)
            assert raw_shapes == len(seen) and weighted_roots == raw_shapes * t
            raw_words += weighted_roots << (t-1)
    print(f"k{kid} n={n} E={''.join(f'{u}{v} ' for u,v in E).strip()} "
          f"bare={unrooted} rooted={rooted} words={words} kernel-labeled-words={raw_words}")
```


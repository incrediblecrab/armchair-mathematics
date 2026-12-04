```python
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import permutations
from random import Random
import networkx as nx

def swap(r, k):
    return r[:k] + (r[k+1], r[k]) + r[k+2:]

P = list(permutations(range(4)))
J = [[P.index(swap(p, k)) for k in range(3)] for p in P]

def braid_flags(G):
    # One move at cut k by agent i, preceded by zero or more opponent moves.
    @cache
    def step(x, i, k):
        seen, todo, ends = {x}, [x], set()
        while todo:
            for y, d in G[todo.pop()].items():
                if d["i"] == i:
                    if d["k"] == k:
                        ends.add(y)
                elif y not in seen:
                    seen.add(y)
                    todo.append(y)
        return ends

    def route(x, i, word):
        ends = {x}
        for k in word:
            ends = {y for z in ends for y in step(z, i, k)}
            if not ends:
                return False
        return True

    one = False
    for x in G:
        for i in (0, 1):
            for s in (0, 1):
                t = s + 1
                a = route(x, i, (s,t,s))
                b = route(x, i, (t,s,t))
                one |= a or b
                if a and b:
                    return 1, 1
    return int(one), 0

def experiment(m):
    rng = Random(315000 + m)
    identity = tuple(range(m))
    truths = []
    while len(truths) < 128:
        b = tuple(rng.sample(identity, m))
        if b not in truths:
            truths.append(b)

    bit = tuple(1 << x for x in identity)
    allbits = (1 << m) - 1
    @lru_cache(8192)
    def rr(a, b):
        j = k = used = first = 0
        for _ in range(m // 2):
            while used & bit[a[j]]:
                j += 1
            x = bit[a[j]]
            first |= x
            used |= x
            while used & bit[b[k]]:
                k += 1
            used |= bit[b[k]]
        return first

    @lru_cache(4096)
    def cuts(r):
        return tuple(swap(r, k) for k in range(m-1))

    def variants(r, s):
        w = r[s:s+4]
        return [r[:s] + tuple(w[j] for j in p) + r[s+4:] for p in P]

    total = Counter()
    witnesses = []
    for trial, b in enumerate(truths):
        truth = (identity, b)
        tops = [[sum(bit[x] for x in r[:h]) for h in range(1, m)] for r in truth]

        @cache
        def counts(i, a):
            own = a if i == 0 else allbits ^ a
            return tuple((own & h).bit_count() for h in tops[i])

        @cache
        def better_somewhere(i, new, old):
            return new != old and any(x > y for x,y in zip(counts(i,new), counts(i,old)))

        @cache
        def alternatives(p, i):
            a, b = p
            if i == 0:
                return tuple(rr(q,b) for q in cuts(a))
            return tuple(rr(a,q) for q in cuts(b))

        @cache
        def active(p, i):
            old = rr(*p)
            return tuple(k for k,a in enumerate(alternatives(p,i))
                         if better_somewhere(i,a,old))

        # Keep every prefix, including different histories to the same entry.
        paths = defaultdict(list)
        paths[truth].append(())
        frontier = [(truth, ())]
        for depth in (1, 2):
            nxt = []
            for p, path in frontier:
                for i in (0,1):
                    for k in active(p,i):
                        q = list(p)
                        q[i] = cuts(p[i])[k]
                        q = tuple(q)
                        newpath = path + ((i,k),)
                        paths[q].append(newpath)
                        nxt.append((q,newpath))
            total[f"prefix_paths_length_{depth}"] += len(nxt)
            frontier = nxt
        total["distinct_prefix_endpoints"] += len(paths)

        candidates = []
        for p in paths:
            windows = [[set(r[s:s+4]) for s in range(m-3)] for r in p]
            n = [[sum(s <= k < s+3 for k in active(p,i)) for s in range(m-3)]
                 for i in (0,1)]
            for s, w in enumerate(windows[0]):
                for t, v in enumerate(windows[1]):
                    overlap = len(w & v)
                    if overlap in (2,3):
                        x, y = n[0][s], n[1][t]
                        candidates.append((p,s,t,overlap,min(x,y),x+y))

        selected = set()
        for slot in range(4):
            avail = (c for c in candidates if c[0] not in selected)
            c = max(avail, default=None, key=lambda c: (
                int(c[4]>0), c[4], c[5], int(c[3] == (3-slot%2)),
                len(paths[c[0]][0]), -c[1]-c[2], -c[1], -c[2]))
            if c is None:
                break
            entry,s,t,overlap,_,_ = c
            selected.add(entry)
            total["windows"] += 1
            total[f"overlap_{overlap}"] += 1
            total[f"entry_depth_{len(paths[entry][0])}"] += 1

            A, B = variants(entry[0],s), variants(entry[1],t)
            bundles = [rr(a,b) for a in A for b in B]
            assert bundles[0] == rr(*entry)
            raw = nx.DiGraph()
            raw.add_node(0)
            todo = [0]
            while todo:
                u = todo.pop()
                a,bidx = divmod(u,24)
                for i in (0,1):
                    for k in range(3):
                        v = (24*J[a][k]+bidx if i == 0 else 24*a+J[bidx][k])
                        if better_somewhere(i,bundles[v],bundles[u]):
                            if v not in raw:
                                todo.append(v)
                            raw.add_edge(u,v,i=i,k=k)

            # A different bundle dominates the chosen one iff the chosen
            # bundle is better at no true prefix. Equal bundles remain ties.
            undom = nx.DiGraph()
            undom.add_node(0)
            for u,v,d in raw.edges(data=True):
                a,bidx = divmod(u,24)
                i, chosen = d["i"], bundles[v]
                opts = (*alternatives((A[a],B[bidx]),i), bundles[u])
                if all(z == chosen or better_somewhere(i,chosen,z) for z in opts):
                    undom.add_edge(u,v,**d)
            undom = undom.subgraph({0} | nx.descendants(undom,0)).copy()

            for tag,G in (("raw",raw),("undominated",undom)):
                def add(key, val):
                    total[tag+"_"+key] += val
                add("reachable_vertices",len(G))
                add("reachable_edges",G.number_of_edges())
                key = tag+"_max_reachable"
                total[key] = max(total[key],len(G))
                cyclic = [z for z in nx.strongly_connected_components(G) if len(z)>1]
                add("cyclic_windows",int(bool(cyclic)))
                add("cyclic_SCCs",len(cyclic))
                if not cyclic:
                    key = tag+"_longest_DAG_path"
                    total[key] = max(total[key],nx.dag_longest_path_length(G))
                elif tag == "undominated" and len(witnesses)<4:
                    H = G.subgraph(cyclic[0])
                    cycle = nx.find_cycle(H)
                    approach = nx.shortest_path(G,0,cycle[0][0])
                    def move(u,v):
                        d = G[u][v]
                        return (d["i"], (s,t)[d["i"]]+d["k"])
                    witnesses.append(dict(trial=trial,truth=truth,entry=entry,
                        windows=(s,t),prefixes=paths[entry],
                        approach=[move(u,v) for u,v in zip(approach,approach[1:])],
                        cycle=[move(u,v) for u,v in cycle]))
                one,both = braid_flags(G)
                add("windows_with_a_projected_braid_route",one)
                add("windows_with_both_routes_from_same_state",both)
        total["truths_with_selected_entry"] += int(bool(selected))
    print("m =",m,"seed =",315000+m,"truths =",len(truths),
          "RR table cells =",576*total["windows"])
    for k in sorted(total):
        print(k,total[k])
    for w in witnesses:
        print("CANDIDATE (zero-based agents, cuts and window starts)",w)
    print(flush=True)

for m in (12,14):
    experiment(m)
```

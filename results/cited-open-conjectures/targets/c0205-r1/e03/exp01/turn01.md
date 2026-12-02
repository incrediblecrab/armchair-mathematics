```python
from itertools import combinations, permutations, product
from collections import Counter
from hashlib import sha256

seed = [394,457,56,387,97,22,52,84,100]
A = {(u,v) for u,row in enumerate(seed) for v in range(9) if row >> v & 1}
n = 15
V = (1 << n) - 1
deletions = [sum(1 << v for v in S) for k in range(3)
             for S in combinations(range(n), k)]
assert len(A) == 31 and len(deletions) == 121

def good(p, q):
    return min(p,q) >= 3 and max(p,q) > 3

def vertices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def reach(rows, root, live):
    seen = front = 1 << root
    while front:
        nxt = 0
        for u in vertices(front):
            nxt |= rows[u]
        front = nxt & live & ~seen
        seen |= front
    return seen

def inspect(key, edges, present, removable):
    rows, rev = [0]*n, [0]*n
    for i in vertices(present):
        u,v = edges[i]
        rows[u] |= 1 << v
        rev[v] |= 1 << u
    print("EXAMPLE (a,b,reverse,images of second 7,8,b):", key)
    print("outgoing masks:", rows)
    print("(indegree,outdegree):", [(q.bit_count(),p.bit_count()) for q,p in zip(rev,rows)])
    passes = Counter()
    for S in deletions:
        live = V ^ S
        root = next(vertices(live))
        assert reach(rows,root,live) == reach(rev,root,live) == live
        passes[S.bit_count()] += 1
    print("direct forward/reverse reachability passes by deletion size:", dict(passes))
    witnesses, rem = [], []
    for i in vertices(present):
        u,v = edges[i]
        rows[u] ^= 1 << v
        for S in deletions:
            if S & ((1 << u) | (1 << v)):
                continue
            L = reach(rows,u,V ^ S)
            if not (L >> v & 1):
                witnesses.append((u,v,tuple(vertices(S)),L))
                break
        else:
            rem.append((u,v))
        rows[u] ^= 1 << v
    assert rem == [edges[i] for i in vertices(removable)]
    print("independently verified removable arcs:", rem)
    if not rem:
        print("criticality witnesses (tail,head,deleted vertices,reachable mask):", witnesses)
    else:
        import networkx as nx
        G = nx.DiGraph()
        G.add_nodes_from(range(n))
        G.add_edges_from(edges[i] for i in vertices(present))
        u,v = rem[0]
        G.remove_edge(u,v)
        paths = list(nx.node_disjoint_paths(G,u,v))[:3]
        assert len(paths) == 3 and sum(len(p)-2 for p in paths) == len(
            {w for p in paths for w in p[1:-1]})
        print("three bypasses of", (u,v), ":", paths)

def search():
    total, opt_hist, hist = Counter(), Counter(), Counter()
    best = None
    digest = sha256()
    for a,b,flip in product((0,2),(0,2),(False,True)):
        group = []
        for images in permutations((7,8,a)):
            key = (a,b,flip,images)
            m = dict(zip((7,8,b),images))
            m.update(zip(sorted(set(range(9))-set(m)),range(9,15)))
            edges = sorted(A | {(m[v],m[u]) if flip else (m[u],m[v]) for u,v in A})
            ALL = (1 << len(edges)) - 1
            out, inc = [0]*n, [0]*n
            for i,(u,v) in enumerate(edges):
                out[u] |= 1 << i
                inc[v] |= 1 << i
            dp = [x.bit_count() for x in out]
            dm = [x.bit_count() for x in inc]
            assert all(map(good,dp,dm))
            # The degree condition is upward closed. If the host minus e
            # already fails it, every degree-admissible subgraph must keep e.
            opt = sum(1 << i for i,(u,v) in enumerate(edges)
                      if good(dp[u]-1,dm[u]) and good(dp[v],dm[v]-1))
            fixed = ALL ^ opt
            opt_hist[opt.bit_count()] += 1

            tails, heads = [0]*(V+1), [0]*(V+1)
            for X in range(1,V+1):
                bit = X & -X
                j = bit.bit_length()-1
                tails[X] = tails[X ^ bit] | out[j]
                heads[X] = heads[X ^ bit] | inc[j]
            cuts = set()
            for s,t in combinations(range(n),2):
                live = V ^ (1 << s) ^ (1 << t)
                L = (live-1) & live
                while L:
                    cut = tails[L] & heads[live ^ L]
                    f = cut & fixed
                    if not (f & (f-1)):
                        cuts.add(cut)
                    L = (L-1) & live
            assert 0 not in cuts
            # Two fixed crossing arcs make a cut irrelevant even after one
            # arc deletion. All other cuts were retained, in both directions.
            cuts = sorted(cuts, key=lambda x:(x.bit_count(),x))
            local, admissible = Counter(), 0
            sub = opt
            while True:
                P = fixed | sub
                if all(good((P&o).bit_count(),(P&i).bit_count()) for o,i in zip(out,inc)):
                    admissible += 1
                    essential = 0
                    for cut in cuts:
                        cross = cut & P
                        if not cross:
                            break
                        if not (cross & (cross-1)):
                            essential |= cross
                    else:
                        rem = P ^ essential
                        r = rem.bit_count()
                        local[r] += 1
                        if best is None or r < best[0]:
                            best = (r,key,edges,P,rem)
                        if not r:
                            inspect(key,edges,P,rem)
                            return
                if not sub:
                    break
                sub = (sub-1) & opt
            assert local
            hist.update(local)
            total.update(hosts=1, enumerated=1 << opt.bit_count(),
                         degree_admissible=admissible, strongly3=sum(local.values()))
            group.append(min(local))
            digest.update(repr((key,len(edges),opt.bit_count(),admissible,
                                sorted(local.items()))).encode("ascii") + b"\n")
        print("a,b,reverse; minima in permutations((7,8,a)) order:",
              a,b,flip,group,flush=True)
    print("totals (host-labelled):",dict(total))
    print("optional arc counts -> hosts:",sorted(opt_hist.items()))
    print("removable arcs -> strong degree-admissible candidates:",sorted(hist.items()))
    print("per-host results SHA256:",digest.hexdigest())
    inspect(*best[1:])

search()
```

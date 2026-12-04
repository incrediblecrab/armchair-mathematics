```python
from itertools import permutations, product, accumulate
from collections import deque
from functools import lru_cache
from operator import or_
from time import monotonic

def rr(p, q, forks=None):
    m = len(p)
    used = first = j = k = 0
    for t in range(m):
        if t % 2 == 0:
            while used & p[j]:
                j += 1
            g = p[j]
            if forks is not None and j+1 < m and not (used & p[j+1]):
                forks.append((0, j))
            first |= g
            j += 1
        else:
            while used & q[k]:
                k += 1
            g = q[k]
            if forks is not None and k+1 < m and not (used & q[k+1]):
                forks.append((1, k))
            k += 1
        used |= g
    return first

def search(truth, cap=8192):
    start = tuple(tuple(1 << x for x in r) for r in truth)
    tops = [tuple(accumulate(r, or_))[:-1] for r in start]

    @lru_cache(None)
    def retain(i, gained, lost):
        return any((gained & h).bit_count() > (lost & h).bit_count()
                   for h in tops[i])

    states, ids, parents = [start], {start: 0}, [None]
    adj, indeg = [], [0]
    omitted = edges = 0
    for s, prof in enumerate(states):
        forks = []
        before = rr(*prof, forks)
        out = []
        # Every omitted cut has identical picks: its upper item was not
        # picked by the mover with its lower neighbor still available.
        for i, j in forks:
            r = prof[i]
            w = r[:j] + (r[j+1], r[j]) + r[j+2:]
            dest = (prof[0], w) if i else (w, prof[1])
            after = rr(*dest)
            if before == after:
                continue
            g, l = after & ~before, before & ~after
            if i:
                g, l = l, g
            if not retain(i, g, l):
                continue
            v = ids.get(dest)
            if v is None:
                if len(states) == cap:
                    omitted += 1
                    continue
                v = len(states)
                ids[dest] = v
                states.append(dest)
                parents.append((s, (i+1, j+1)))
                indeg.append(0)
            out.append((v, (i+1, j+1)))
            indeg[v] += 1
            edges += 1
        adj.append(out)

    queue = deque(i for i, d in enumerate(indeg) if not d)
    depth = [0] * len(states)
    processed = 0
    while queue:
        s = queue.popleft()
        processed += 1
        for v, move in adj[s]:
            depth[v] = max(depth[v], depth[s]+1)
            indeg[v] -= 1
            if not indeg[v]:
                queue.append(v)
    cyclic = processed != len(states)
    if cyclic:
        import networkx as nx
        graph = nx.DiGraph()
        for u, row in enumerate(adj):
            for v, move in row:
                graph.add_edge(u, v, move=move)
        loop = nx.find_cycle(graph)
        u = loop[0][0]
        prefix = []
        while parents[u] is not None:
            u, move = parents[u]
            prefix.append(move)
        print("RETAINED LOOP (not yet a BR certificate)", truth,
              "prefix", prefix[::-1],
              "loop", [graph[a][b]["move"] for a,b in loop], flush=True)
    retain.cache_clear()
    return len(states), edges, omitted, cyclic, None if cyclic else max(depth)

def insert(r, g, pos):
    return r[:pos] + (g,) + r[pos:]

for k in (5, 6):
    timer = monotonic()
    A = tuple(range(k))
    small = []
    sv = se = 0
    for q in permutations(A):
        v,e,miss,cyc,d = search((A,q))
        assert not miss and not cyc
        sv += v
        se += e
        small.append((-d,q))
    best = sorted(small)[:4]
    print("k", k, "isolated block V/E", sv,se,
          "top four (depth, zero-based order)", [(-z,q) for z,q in best],
          flush=True)

    B = tuple(range(k,2*k))
    x,y = 2*k,2*k+1
    count = complete = truncated = cyclic = V = E = omitted = 0
    max_complete_depth = -1
    max_v = 0
    for (_,a),(_,b) in product(best, repeat=2):
        for i,j,h,l in product((1,k-1), repeat=4):
            t1 = insert(A,x,i) + insert(B,y,j)
            t2 = insert(a,y,h) + insert(tuple(k+z for z in b),x,l)
            v,e,miss,cyc,d = search((t1,t2))
            count += 1
            V += v
            E += e
            omitted += miss
            max_v = max(max_v,v)
            complete += not miss
            truncated += bool(miss)
            cyclic += cyc
            if not miss and not cyc:
                max_complete_depth = max(max_complete_depth,d)
            if count % 64 == 0:
                print("m",2*k+2,"truths",count,"complete",complete,
                      "truncated",truncated,"graphs with cycle",cyclic,
                      "V/E",V,E,"omitted edges",omitted,
                      "max vertices/truth",max_v,
                      "max complete DAG depth",max_complete_depth,
                      "elapsed sec",round(monotonic()-timer,1),flush=True)
```

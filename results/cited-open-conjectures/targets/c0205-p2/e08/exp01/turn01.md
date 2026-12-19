```python
import itertools as it
import json
import os
import tempfile
from collections import Counter, defaultdict
from functools import lru_cache

import networkx as nx

def rooted(T, v, parent, color):
    return str(color[v]) + "(" + "".join(sorted(
        rooted(T, w, v, color) for w in T[v] if w != parent
    )) + ")"

# Each component is a free tree with a distinguished bipartition, including singletons.
trees = defaultdict(list)
for n in range(1, 13):
    seen = set()
    for T in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
        base = nx.single_source_shortest_path_length(T, 0)
        centers = nx.center(T)
        for flip in range(2):
            col = {v: (base[v] + flip) % 2 for v in T}
            code = min(rooted(T, v, None, col) for v in centers)
            if code in seen:
                continue
            seen.add(code)
            R = sorted(v for v in T if col[v] == 0)
            C = sorted(v for v in T if col[v] == 1)
            E = tuple((i, C.index(y)) for i, x in enumerate(R) for y in T[x])
            trees[n].append((len(R), len(C), E))
    trees[n].sort()

def forests(r, s):
    for a in range(1, 5):
        for b in range(a, (14-a)//2 + 1):
            c = 14-a-b
            for i, A in enumerate(trees[a]):
                for j, B in enumerate(trees[b]):
                    if a == b and j < i:
                        continue
                    for k, C in enumerate(trees[c]):
                        if b == c and k < j:
                            continue
                        parts = (A, B, C)
                        if sum(P[0] for P in parts) != r:
                            continue
                        x = y = 0
                        E, comps = [], []
                        for nr, nc, edges in parts:
                            E.extend((x+u, y+v) for u, v in edges)
                            comps.append(tuple(range(x,x+nr)) +
                                         tuple(range(r+y,r+y+nc)))
                            x += nr
                            y += nc
                        assert (x,y,len(E)) == (r,s,11)
                        yield tuple(E), comps

def marks(t):
    for I in it.combinations_with_replacement(range(t), 8-t):
        yield tuple(I.count(i) for i in range(t))

@lru_cache(None)
def possible_counts(I, O, c):
    # Necessary inequalities for three triple supports and t-3 quadruples.
    # c touch I. Enumerate how many of the touched supports are triples.
    u, v = len(I), len(O)
    t = u+v
    if not u <= c <= t or max(I) > c:
        return False
    for a in range(max(0,c-(t-3)), min(3,c)+1):
        inside = (3,)*a + (4,)*(c-a)
        outside = (3,)*(3-a) + (4,)*(t-3-c+a)
        if any(d > v for d in outside):
            continue
        if sum(I) < sum(max(1,d-v) for d in inside):
            continue
        if any(sum(I[:j]) > sum(min(d,j) for d in inside)
               for j in range(1,u+1)):
            continue
        if any(sum(O[:j]) > sum(min(d,j) for d in outside) +
               sum(min(d-1,j) for d in inside) for j in range(1,v+1)):
            continue
        return True
    return False

def side_options(t, E, extra, transpose):
    adj = [[] for _ in range(t)]
    for e, (x,y) in enumerate(E):
        if transpose:
            x,y = y,x
        adj[x].append((y,e))
    margin = tuple(5+extra[i]-len(adj[i]) for i in range(t))
    opts = [0]*11
    if not all(1 <= d <= t for d in margin):
        return margin, opts
    for U in range(1,1<<t):
        u = U.bit_count()
        sel = [i for i in range(t) if U>>i & 1]
        touched = 0
        repeated = 0
        for i in sel:
            for j,e in adj[i]:
                repeated |= touched & (1<<j)
                touched |= 1<<j
        f = touched.bit_count()
        if f > 3 or touched == repeated:
            continue
        I = tuple(sorted((margin[i] for i in sel), reverse=True))
        O = tuple(sorted((margin[i] for i in range(t) if not U>>i & 1),
                         reverse=True))
        if not possible_counts(I,O,u+3-f):
            continue
        for i in sel:
            # Every other high vertex in U avoids the unique neighbor y,
            # hence all its entries are in the u+2 columns outside W.
            if any(5+extra[z] > u+2 for z in sel if z != i):
                continue
            for j,e in adj[i]:
                if not repeated>>j & 1:
                    opts[e] |= 1 << (12-u if transpose else u)
    return margin, opts

def spend_ok(E, r, ex, opts):
    # For q=|U|, the row spends 11-q and the column q-1.
    # Lemma 2.1 requires the total spent at i to be at most 9-ex[i].
    opts = opts.copy()
    ends = [[] for _ in ex]
    for e,(i,j) in enumerate(E):
        ends[i].append(e)
        ends[r+j].append(e)
    while True:
        changed = False
        for i, inc in enumerate(ends):
            mins = [(11-(opts[e].bit_length()-1) if i < r else
                     (opts[e]&-opts[e]).bit_length()-2) for e in inc]
            spare = 9-ex[i]-sum(mins)
            if spare < 0:
                return False
            for e,m in zip(inc,mins):
                if i < r:
                    keep = -1 << max(0,11-m-spare)
                else:
                    keep = (1 << (m+spare+2))-1
                new = opts[e] & keep
                if not new:
                    return False
                if new != opts[e]:
                    opts[e] = new
                    changed = True
        if not changed:
            return True

fd, path = tempfile.mkstemp(prefix="heavy11-",suffix=".jsonl")
with os.fdopen(fd,"w") as out:
    for r,s in ((7,7),(6,8)):
        count = Counter()
        for E, comps in forests(r,s):
            count["forests"] += 1
            deg = [0]*14
            for i,j in E:
                deg[i] += 1
                deg[r+j] += 1
            noiso = min(deg) > 0
            cap = [10-len(K) for K in comps]
            # With no isolates, a leaf cannot spend *all* its nonneighbors:
            # then the other vertices of its fragment would have to be
            # supported entirely on low vertices, impossible on either side.
            leaf = [sum(deg[v]==1 for v in K) if noiso else 0 for K in comps]
            cacheR,cacheC = {},{}
            for X,Y in it.product(marks(r),marks(s)):
                count["mark_placements"] += 1
                ex = X+Y
                if any(not 1 <= 5+ex[i]-deg[i] <= (r if i<r else s)
                       for i in range(14)):
                    count["mixed_degree_fail"] += 1
                    continue
                budgets = [c-sum(ex[v] for v in K) for c,K in zip(cap,comps)]
                if min(budgets)<0:
                    count["component_fail"] += 1
                    continue
                if any(b < l for b,l in zip(budgets,leaf)):
                    count["leaf_fail"] += 1
                    continue
                if X not in cacheR:
                    cacheR[X] = side_options(r,E,X,False)
                if Y not in cacheC:
                    cacheC[Y] = side_options(s,E,Y,True)
                dR, R = cacheR[X]
                dC, C = cacheC[Y]
                opts = [a|b for a,b in zip(R,C)]
                if not all(opts):
                    count["individual_pure_fail"] += 1
                    continue
                if not spend_ok(E,r,ex,opts):
                    count["joint_spending_fail"] += 1
                    continue
                count["pending_exact_blocks"] += 1
                out.write(json.dumps([r,s,E,X,Y,dR,dC])+"\n")
        assert count["mark_placements"] == sum(v for k,v in count.items()
            if k not in ("forests","mark_placements"))
        print((r,s),dict(count),flush=True)
print("surviving inputs:",path,"bytes:",os.path.getsize(path))
if os.path.getsize(path) < 40000:
    with open(path) as f:
        print(f.read())
```

```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement
import networkx as nx

# Orient by transposition: X has size 7 and contains the unique vertex
# of slack degree 5; Y has size 8 and all its slack degrees are 4.
# A witness with |L|=m costs m-1 zeros at its head and 12-m at its tail.
# Total unused zeros = 14*10+9-12*11 = 17, so two isolates are impossible.
# A leaf cannot have zero unused zeros: on its pivot side L union S
# would consist solely of Y vertices, and every nonpivot vertex of L
# would be a heavy isolate. For a normal leaf |L|=2, too small for its
# nonpivot vertex to have outdegree 4 into L union S. For the exceptional
# leaf |L|=3, giving two isolates. Transpose for a head leaf.
# Thus every nontrivial component has order <=9 (11-v >= two leaf zeros).

def tree_key(G, color, mark):
    def rooted(v, p):
        return (color[v], v == mark,
                tuple(sorted(rooted(w, v) for w in G[v] if w != p)))
    return min(rooted(v, None) for v in nx.center(G))

parts = defaultdict(list)
for n in range(1, 10):
    trees = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    seen = set()
    for G in trees:
        col = nx.bipartite.color(G)
        for flip in range(2):
            c = {v: col[v] ^ flip for v in G}  # 0=X, 1=Y
            for mark in [None] + [v for v in G if not c[v]]:
                if any(G.degree(v) > 4 + (v == mark) for v in G):
                    continue
                if n > 1 and sum(d == 1 for _, d in G.degree()) > 11-n-(mark is not None):
                    continue
                key = tree_key(G, c, mark)
                if key in seen:
                    continue
                seen.add(key)
                vs = sorted(G)
                idx = {v:i for i,v in enumerate(vs)}
                parts[n].append((tuple(c[v] for v in vs),
                                 -1 if mark is None else idx[mark],
                                 tuple((idx[a],idx[b]) for a,b in G.edges())))

@lru_cache(None)
def mixed_sizes(du, dv, sv, rep_tail, rep_head):
    # du,dv are heavy degrees; slack degrees are 4 at u and sv at v.
    sizes = set()
    for sx in range(3):
        sy = 2-sx
        for lx in range(1, 7-sx):
            rx = 7-sx-lx
            for ry in range(1, 8-sy):
                ly = 8-sy-ry
                ox, oy, tx, ty = lx+sx, ly+sy, rx+sx, ry+sy
                if du-1 > ox or dv-1 > ty or 4-du > oy-1 or sv-dv > tx-1:
                    continue
                # Every three-path fan uses all four gates. Repeated
                # endpoints must be the source/target of *every* such fan.
                if (rep_tail and lx != 1) or (rep_head and ry != 1):
                    continue
                a, b = max(0,4-ox), max(0,4-ty)
                if a > 1+rep_tail or b > 1+rep_head:
                    continue
                # At least one L->L gate, one R->R gate. Gates out of
                # LX and gates into RY are disjoint by sole crossing.
                if max(1,lx*a) + max(1,ry*b) > 4:
                    continue
                sizes.add(lx+ly)
    return frozenset(sizes)

def run(components):
    cols, marks, edges, roots = [], [], [], []
    for c, m, es in components:
        o = len(cols)
        roots.append(o)
        cols.extend(c)
        marks.extend([o+m] if m >= 0 else [])
        edges.extend((o+a,o+b) if c[a] else (o+b,o+a) for a,b in es)
    if sum(cols) != 8 or len(marks) != 1:
        return
    mark, = marks
    adj = [[] for _ in cols]
    nb = [0]*15
    for j,(u,v) in enumerate(edges):
        for a,b in ((u,v),(v,u)):
            adj[a].append((j,b))
            nb[a] |= 1<<b
    stats["colored marked forests"] += 1
    pure = [[] for _ in edges]
    tight = {}
    for color in (0,1):
        shore = sum(1<<v for v,c in enumerate(cols) if c == color)
        U = shore
        while U:
            us = [v for v in range(15) if U>>v & 1]
            t = len(us)
            N = 0
            E = 0
            for v in us:
                N |= nb[v]
                E += len(adj[v])
            r = N.bit_count()
            z = 3-r
            # A tight set has z external same-shore neighbors, each
            # supplying <=3 arcs. At least 3 arcs leave U (enter in
            # the transposed calculation), by strong 3-connectivity.
            if (0 <= z <= shore.bit_count()-t and
                E >= t + ((U>>mark)&1) + 3 - 3*z and
                all(4+(v == mark) <= t-1+z+len(adj[v]) for v in us)):
                tight[U] = N
                for v in us:
                    for j,w in adj[v]:
                        if (nb[w] & U).bit_count() == 1:
                            pure[j].append((U, t if color else 13-t))
            U = (U-1) & shore

    if all(pure):
        stats["all edges individually pure-eligible"] += 1
        def compatible(A,B):
            I = A&B
            return (not I or (I in tight and (A|B) in tight and
                              tight[I] == (tight[A]&tight[B])))
        # Exact simultaneous choice in this necessary relaxation:
        # intersecting tight sets have tight intersection/union and
        # equality of the closed-neighborhood submodularity inequality.
        def choose(todo):
            if not todo:
                return True
            i = min(range(len(todo)), key=lambda j: len(todo[j]))
            rest = todo[:i] + todo[i+1:]
            return any(choose([[B for B in opts if compatible(A,B)]
                               for opts in rest]) for A in todo[i])
        if choose([[U for U,m in opts] for opts in pure]):
            stats["all-pure survives uncrossing"] += 1

    def fits(allowed):
        # Children need only minimize their cost at the parent, but
        # each edge must choose the SAME size on its two incident lines.
        def visit(v, parent):
            cost = 0
            for j,w in adj[v]:
                if w == parent:
                    continue
                rem = visit(w,v)
                possible = [(12-m if cols[v] else m-1) for m in allowed[j]]
                ok = [c for c in possible if 11-c <= rem]
                if not ok:
                    return -100
                cost += min(ok)
            return 10-(v == mark)-cost
        return all(visit(root,-1) >= 0 for root in roots)

    for rt,rh in ((0,0),(1,0),(0,1),(1,1)):
        mixes = [mixed_sizes(len(adj[u]),len(adj[v]),4+(v==mark),rt,rh)
                 for u,v in edges]
        opts = [M.union(m for _,m in P) for M,P in zip(mixes,pure)]
        if not fits(opts):
            continue
        tag = f"gate repeats ({rt},{rh})"
        stats[tag+": fits budgets"] += 1
        viable_roots = 0
        for j,M in enumerate(mixes):
            if fits(opts[:j]+[M]+opts[j+1:]):
                viable_roots += 1
        stats[tag+": mixed-root placements before gate labeling"] += viable_roots
        if viable_roots:
            stats[tag+": forests admitting a mixed root"] += 1

stats = Counter()
for orders in combinations_with_replacement(range(1,10),3):
    if sum(orders) != 15:
        continue
    a,b,c = orders
    for i,A in enumerate(parts[a]):
        for j,B in enumerate(parts[b]):
            if a == b and j < i:
                continue
            for h,C in enumerate(parts[c]):
                if b == c and h < j:
                    continue
                run((A,B,C))
for k,v in sorted(stats.items()):
    print(k,v)
print("all-pure survives uncrossing:",stats["all-pure survives uncrossing"])
print("Counts are necessary-condition counts, not certified digraphs.")
```

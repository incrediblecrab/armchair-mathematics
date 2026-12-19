```python
from collections import Counter
from itertools import combinations, product
import networkx as nx
from pysat.solvers import Solver

# With at most one isolate, enumerate every exceptional small witness shape.
# X is viewed in its original orientation, Y in the transpose.
bad = []
for r in (1, 2):
    for isolates, companions, second_at_pivot in product(range(2), range(2), range(2)):
        if r == 1 and (companions or second_at_pivot):
            continue
        if r == 2 and not (companions or second_at_pivot):
            continue
        heavy_degrees = [1 + second_at_pivot] + [0]*isolates + [1]*companions
        t = len(heavy_degrees)
        if all((t-1) + (3-r) + deg >= 4 for deg in heavy_degrees):
            bad.append((r, heavy_degrees))
assert not bad
print("r=1, or r=2 with at most one nonpivot companion leaf: viable shapes", bad)
print("singleton: tight boundary 3 equals indegree, but required indegree >=4")
print("r=3: internal arcs <=3t-3 by outgoing expansion; heavy demand >=t+3, forest maximum t+2")

# A closed-predecessor coverage indicator sees three relevant Venn regions.
slack = Counter()
for common, left, right in product((False, True), repeat=3):
    s = int(common or left) + int(common or right) - int(common) - int(common or left or right)
    slack[s] += 1
assert min(slack) == 0
print("closed-predecessor submodularity, eight region patterns:", dict(slack))
for n, d in ((14,8), (15,8), (15,9), (15,10)):
    mu, h, excess = n-4, d+3, 2*d-n
    print("n,d,unused,lower bounds for 2 and 3 isolates:",
          n, d, (n-h)*mu-2*d, 2*(mu-1)-excess, 3*(mu-1)-excess)

# Both isolates are in X after possibly transposing. The two other
# component orders sum to 13, so they differ. Keep both inequivalent
# shore orientations of each unlabelled tree.
def tree_types(n):
    types = []
    for g in nx.nonisomorphic_trees(n):
        color = nx.bipartite.color(g)
        centers = nx.center(g)
        seen = set()
        for flip in range(2):
            def code(v, parent):
                return (color[v] ^ flip, tuple(sorted(code(w,v) for w in g[v] if w != parent)))
            key = min(code(v,None) for v in centers)
            if key in seen:
                continue
            seen.add(key)
            x, y = ([v for v in g if color[v] ^ flip == b] for b in (0,1))
            edges = tuple((y.index(v),i) for i,u in enumerate(x) for v in g[u])
            types.append((len(x),len(y),edges))
    return types

trees = {n:tree_types(n) for n in range(2,12)}
deletions = [sum(1 << v for v in S) for t in range(3) for S in combinations(range(15),t)]
assert len(deletions) == 121
ALL = (1 << 15)-1

def reach(rows, start, live):
    seen = front = start
    while front:
        bit = front & -front
        front ^= bit
        new = rows[bit.bit_length()-1] & live & ~seen
        seen |= new
        front |= new
    return seen

def search(sx, heavy, count):
    shores = (tuple(range(sx)),tuple(range(sx,15)))
    nb = [set() for _ in range(15)]
    for y,x in heavy:
        nb[y].add(x)
        nb[x].add(y)
    if any(sum(max(0,len(nb[v])-4) for v in shore) > 8-len(shore) for shore in shores):
        return
    count["degree feasible"] += 1
    options = []
    costs = {e:set() for e in heavy}
    for side,shore in enumerate(shores):
        for t in range(2,len(shore)+1):
            for U in combinations(shore,t):
                opposite = set().union(*(nb[v] for v in U))
                c = 3-len(opposite)
                if c not in (0,1,2):
                    continue
                need = [max(0,4-len(nb[v])) for v in U]
                if max(need) > t-1+c or sum(need) > 3*t-3+c*min(3,t):
                    continue
                outside = set(shore).difference(U)
                if len(outside) < c or (len(outside) > c and len(outside) < 3):
                    continue
                eligible = []
                for p in opposite:
                    targets = nb[p].intersection(U)
                    if len(targets) == 1:
                        v = next(iter(targets))
                        eligible.append((p,v) if side == 0 else (v,p))
                if not eligible:
                    continue
                for e in eligible:
                    costs[e].add(t-1 if side == 0 else 12-t)
                for T in combinations(sorted(outside),c):
                    options.append((side,U,outside.difference(T),eligible))
    if not all(costs.values()):
        return
    count["all 11 individually eligible"] += 1
    spent = [0]*15
    for (y,x),cs in costs.items():
        spent[y] += min(cs)
        spent[x] += 11-max(cs)
    if any(spent[v] > 14-max(4,len(nb[v])) for v in range(15)):
        return
    count["shared SAT instances"] += 1

    with Solver(name="g4") as sat:
        top = 0
        def var():
            nonlocal top
            top += 1
            return top
        def bounds(ls, lo, hi):
            if lo > len(ls) or hi < 0 or lo > hi:
                sat.add_clause([])
                return
            if lo > 0:
                for a in combinations(ls,len(ls)-lo+1):
                    sat.add_clause(list(a))
            if hi < len(ls):
                for a in combinations(ls,hi+1):
                    sat.add_clause([-v for v in a])

        A = {(i,j):var() for i in range(15) for j in range(15) if i != j
             and not (i >= sx and j < sx)}
        gate = [var() for _ in range(15)]
        bounds(gate[:sx],3,3)
        def internal(side,i,j):
            return A[i,j] if side == 0 else A[j,i]
        for side,shore in enumerate(shores):
            for v in shore:
                gs = [A[v,w] if side == 0 else A[w,v] for w in shores[1-side]]
                bounds(gs,0,1)
                sat.add_clause([-gate[v]]+gs)
                for g in gs:
                    sat.add_clause([-g,gate[v]])
                bounds([gate[v]]+[internal(side,v,w) for w in shore if w != v],3,3)
                bounds([internal(side,w,v) for w in shore if w != v],
                       max(0,4-len(nb[v])), 4+int(len(shore)==7)-len(nb[v]))
        supports = {e:[] for e in heavy}
        for side,U,forbidden,eligible in options:
            w = var()
            for e in eligible:
                supports[e].append(w)
            for i in forbidden:
                for j in U:
                    sat.add_clause([-w,-internal(side,i,j)])
        for ls in supports.values():
            sat.add_clause(ls)

        while sat.solve():
            count["models subjected to intact checks"] += 1
            positive = set(v for v in sat.get_model() if v > 0)
            arcs = sorted(heavy + [e for e,v in A.items() if v in positive])
            assert len(arcs) == len(set(arcs)) == 53
            out, inc = [0]*15,[0]*15
            for i,j in arcs:
                out[i] |= 1 << j
                inc[j] |= 1 << i
            assert all((out[i].bit_count(),inc[i].bit_count()) != (3,3) for i in range(15))
            cuts = set()
            for S in deletions:
                live = ALL ^ S
                start = live & -live
                L = reach(out,start,live)
                if L == live:
                    R = reach(inc,start,live)
                    if R == live:
                        continue
                    L = live ^ R
                cuts.add((L,live ^ L))
            if cuts:
                for L,R in cuts:
                    assert not any((L >> y & 1) and (R >> x & 1) for y,x in heavy)
                    sat.add_clause([v for (i,j),v in A.items() if (L >> i & 1) and (R >> j & 1)])
                continue
            blockers = {}
            for i,j in arcs:
                out[i] ^= 1 << j
                for S in deletions:
                    if S & ((1 << i) | (1 << j)):
                        continue
                    if not reach(out,1 << i,ALL ^ S) & (1 << j):
                        blockers[i,j] = tuple(v for v in range(15) if S >> v & 1)
                        break
                out[i] ^= 1 << j
            assert len(blockers) == 53
            print("CERTIFIED: X=range(%d), 121/121 intact, arcs and blockers:" % sx, blockers, flush=True)
            return True
    count["exhausted SAT instances"] += 1

counts = {s:Counter() for s in (7,8)}
def run():
    for a in range(2,7):
        for xa,ya,ea in trees[a]:
            for xb,yb,eb in trees[13-a]:
                sx = 2+xa+xb
                if sx not in counts:
                    continue
                h = [(sx+y,2+x) for y,x in ea] + [(sx+ya+y,2+xa+x) for y,x in eb]
                assert len(h) == 11 and sx+ya+yb == 15
                counts[sx]["forest types"] += 1
                if search(sx,h,counts[sx]):
                    return
        print("completed component orders", (a,13-a), "cumulative:",
              {s:dict(c) for s,c in counts.items()}, flush=True)
    print("EXHAUSTED; no certified graph.", flush=True)
run()
```

```python
from itertools import combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter
import networkx as nx

def canonical(rows, ncols):
    def relabel(p):
        return tuple(sorted(sum(1 << p[c] for c in range(ncols) if m >> c & 1)
                            for m in rows))
    return min(map(relabel, permutations(range(ncols))))

components = {(0, 1, ()), (1, 0, (0,))}
for order in range(2, 9):
    for tree in nx.nonisomorphic_trees(order):
        color = nx.bipartite.color(tree)
        for side in (0, 1):
            R = [v for v in tree if color[v] == side]
            C = [v for v in tree if color[v] != side]
            if max(len(R), len(C)) <= 6:
                rows = [sum(1 << j for j,c in enumerate(C) if tree.has_edge(r,c)) for r in R]
                components.add((len(R), len(C), canonical(rows, len(C))))

def forests():
    for triple in combinations_with_replacement(sorted(components), 3):
        if sum(t[0] for t in triple) != 6 or sum(t[1] for t in triple) != 6:
            continue
        rows, offset = [], 0
        for nr,nc,masks in triple:
            rows.extend(m << offset for m in masks)
            offset += nc
        yield tuple(rows), tuple(sorted(t[0]+t[1] for t in triple))

def transpose(rows):
    return tuple(sum(1 << r for r in range(6) if rows[r] >> c & 1) for c in range(6))

bits = [tuple(i for i in range(6) if m >> i & 1) for m in range(64)]
pc = int.bit_count

@lru_cache(None)
def low_options(inside, outside):
    # Forbid an inside-high by selected-low rectangle in one mixed block.
    # Return, for each selected-low size, the least possible number of its
    # matched low vertices (degree 3 in this block); 9 denotes impossible.
    ans = [9]*7
    for m in range(4):
        for u in range(4):
            j = m+u
            if len(inside)+j > 6:
                continue  # mixed perfect matching
            ok = True
            for ni in range(len(inside)+1):
                for no in range(len(outside)+1):
                    demand = sum(inside[:ni])+sum(outside[:no])
                    cap = (m*min(3,no) + u*min(4,no)
                           + (3-m)*min(3,ni+no) + (3-u)*min(4,ni+no))
                    if demand > cap:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                ans[j] = min(ans[j],m)
    return tuple(ans)

def options(degrees, mask):
    return low_options(tuple(sorted((5-degrees[v] for v in bits[mask]), reverse=True)),
                       tuple(sorted((5-degrees[v] for v in bits[63^mask]), reverse=True)))

def projected_profiles(rows, cols):
    dr,dc = tuple(map(pc,rows)),tuple(map(pc,cols))
    lowsB = [options(dr,a) for a in range(64)]
    lowsA = [options(dc,b) for b in range(64)]
    profiles = {(x,6+y): [] for x,row in enumerate(rows) for y in bits[row]}
    for a in range(1,64):
        for b in range(1,64):
            edges = [(x,6+y) for x in bits[a] for y in bits[rows[x]&b]]
            if len(edges) != 1:
                continue
            total = 10-pc(a)-pc(b)
            for i in range(max(0,total-6), min(6,total)+1):
                j = total-i
                if lowsA[b][i]+lowsB[a][j] <= 3:
                    # Each fixed low-low matching edge must avoid the rectangle.
                    profiles[edges[0]].append(((b,j),(a,i)))
    return profiles

def tree_support(profiles):
    adj = [[] for _ in range(12)]
    for (x,y), P in profiles.items():
        adj[x].append((y,P,0))
        adj[y].append((x,P,1))
    seen = set()
    def visit(v,parent):
        seen.add(v)
        states = {0:0}
        cap = 1+len(adj[v])  # nonneighbors among lows
        for w,P,side in adj[v]:
            if w == parent:
                continue
            child,childcap = visit(w,v)
            supported = set()
            for p in P:
                m,n = p[1-side]
                if any(not (m&used) and n+cnt<=childcap for used,cnt in child.items()):
                    supported.add(p[side])
            nxt = {}
            for m,n in supported:
                for used,cnt in states.items():
                    if not (m&used) and n+cnt<=cap:
                        z = m|used
                        nxt[z] = min(nxt.get(z,99),n+cnt)
            states = nxt
        return states,cap
    return all(visit(v,-1)[0] for v in range(12) if v not in seen)

counts, bysize, survivors = Counter(), {}, []
for rows,orders in forests():
    c = bysize.setdefault(orders,Counter())
    counts["forests"] += 1
    c["forests"] += 1
    cols = transpose(rows)
    assert sum(map(pc,rows)) == 9
    if max(map(pc,rows+cols)) > 4:
        continue
    counts["mixed_degree_possible"] += 1
    P = projected_profiles(rows,cols)
    if not all(P.values()):
        continue
    counts["individual_witnesses"] += 1
    c["individual"] += 1
    if tree_support(P):
        counts["joint_projected_witnesses"] += 1
        c["joint"] += 1
        survivors.append(rows)
print("Successive necessary filters:", dict(counts))
print("Component orders: (orders, forest classes, individual pass, joint pass)")
for orders,c in sorted(bysize.items()):
    print(orders,c["forests"],c["individual"],c["joint"])
print("Remaining H, six high-column masks in high-row order:", survivors)
```

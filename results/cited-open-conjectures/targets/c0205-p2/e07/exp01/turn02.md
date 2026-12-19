```python
from itertools import combinations, product
from collections import Counter
import networkx as nx

pc = int.bit_count
ALL = 127
def bits(m):
    return [i for i in range(7) if m >> i & 1]
def masks(m, k):
    return [sum(1 << i for i in s) for s in combinations(bits(m), k)]
def tr(a):
    return tuple(sum(1 << i for i, z in enumerate(a) if z >> j & 1)
                 for j in range(7))
def un(a):
    r = 0
    for z in a:
        r |= z
    return r

layouts = {"path+edge": (3,1,4,0,0,0,0),
           "opposite stars": (3,4,4,0,0,0,0),
           "row star+two edges": (3,4,8,0,0,0,0)}

# Project a mixed witness to its two low sets and the two high counts.
# Use the union/intersection expansion inequalities directly, not the
# proposed center, edge-cover, or "at least five" rules.
def mixed_projections(ll):
    lt = tr(ll)
    c, r = pc(un(ll)), pc(un(lt))
    ans = set()
    for I in range(1,128):
        ni = un(ll[t] for t in bits(I))
        i = pc(I)
        for J in range(1,128):
            if ni & J:
                continue
            nj = un(lt[t] for t in bits(J))
            j = pc(J)
            for u in range(1,8):
                v = 12-i-j-u
                if not 1 <= v <= 7:
                    continue
                if 7-v+pc(ni) < i+3 or 7-u+pc(nj) < j+3:
                    continue
                if any(4-pc(ll[t]) > 7-v for t in bits(I)):
                    continue
                if any(4-pc(lt[t]) > 7-u for t in bits(J)):
                    continue
                if u+i+3 + 7+c < min(14,10+u) + i+4:
                    continue
                if v+j+3 + 7+r < min(14,10+v) + j+4:
                    continue
                ans.add((I,J,u,v))
    return ans

proj = {ll: mixed_projections(ll)
        for ll in set(layouts.values()) | {tr(v) for v in layouts.values()}}
for name,ll in layouts.items():
    print(name, "mixed low masks and high counts (I,J,u,v):",
          sorted(proj[ll]), flush=True)

def survivors():
    types = {s: [] for s in range(1,13)}
    for s in types:
        for g in ([nx.empty_graph(1)] if s == 1 else nx.nonisomorphic_trees(s)):
            color = nx.bipartite.color(g)
            centers = nx.center(g)
            seen = set()
            for f in (0,1):
                def code(x,p):
                    return (color[x]^f, tuple(sorted(code(w,x) for w in g[x]
                                                     if w != p)))
                key = min(code(x,None) for x in centers)
                if key in seen:
                    continue
                seen.add(key)
                R = sorted(x for x in g if color[x] == f)
                C = sorted(set(g)-set(R))
                if max(len(R),len(C)) <= 7:
                    types[s].append((tuple(sum(1 << j for j,y in enumerate(C)
                                               if y in g[x]) for x in R),len(C)))
    answer = []
    total = 0
    for a in range(1,5):
        for b in range(a,(14-a)//2+1):
            c = 14-a-b
            for i,t in enumerate(types[a]):
                for j,u in enumerate(types[b]):
                    if a == b and i > j:
                        continue
                    for k,v in enumerate(types[c]):
                        if b == c and j > k:
                            continue
                        parts = (t,u,v)
                        if sum(len(z) for z,n in parts) != 7:
                            continue
                        total += 1
                        if c > 10:
                            continue
                        rs, comps, off = [], [], 0
                        for z,n in parts:
                            comps.append(tuple(range(len(rs),len(rs)+len(z))) +
                                         tuple(range(7+off,7+off+n)))
                            rs.extend(m << off for m in z)
                            off += n
                        rs = tuple(rs)
                        deg = [pc(z) for z in rs+tr(rs)]
                        if max(deg) > 4:
                            continue
                        if all(2*sum(deg[t] == 1 for t in comp) <= 10-len(comp)
                               for comp in comps):
                            answer.append((rs,comps,deg))
    assert (total,len(answer)) == (1981,8)
    return answer

# Independent, SAT-free necessary test for a q=4 leaf rectangle.
# Enumerate the actual supports of all four selected rows. The other
# ten rows are left free; this deliberately relaxes joint feasibility.
def local_q4(rs,ll,x,mixed):
    y = bits(rs[x])[0]
    cs, lt = tr(rs), tr(ll)
    for h in range(3):
        for H in masks(ALL ^ (1 << y),h):
            for L in masks(ALL,6-h):
                # H,L form the six columns outside W.
                fillers = [(t, [rs[t] | z << 7 for z in masks(L,5-pc(rs[t]))])
                           for t in range(7) if t != x and not rs[t] & ~H]
                if mixed:
                    fillers += [(7+t, [ll[t] << 7 | z
                                       for z in masks(H,4-pc(ll[t]))])
                                for t in range(7) if not ll[t] & ~L]
                fillers = [(t,z) for t,z in fillers if z]
                for triple in combinations(fillers,3):
                    ids = [x]+[t for t,z in triple]
                    I = sum(1 << (t-7) for t in ids if t >= 7)
                    if bool(I) != mixed:
                        continue
                    if mixed and (I,ALL^L,4-pc(I),7-h) not in proj[ll]:
                        continue
                    for X in masks(L,4):
                        for other in product(*(z for t,z in triple)):
                            ns = (rs[x] | X << 7,)+other
                            # Check all nonempty subsets of these four
                            # rows for 3-expansion and high-row domination.
                            if any(pc(un(S)) < n+3 for n in (2,3,4)
                                   for S in combinations(ns,n)):
                                continue
                            if any(i != j and ids[i] < 7 and ns[j] & ALL
                                   and not ns[j] & ~ns[i]
                                   for i in range(4) for j in range(4)):
                                continue
                            # Individual column margins after fixing all
                            # mixed entries incident to the selected rows.
                            ok = True
                            for b in range(14):
                                target = (5-pc(cs[b]) if b < 7
                                          else 4-pc(lt[b-7]))
                                rr = [j for j,t in enumerate(ids)
                                      if (t < 7) != (b < 7)]
                                used = sum(ns[j] >> b & 1 for j in rr)
                                if not used <= target <= used+7-len(rr):
                                    ok = False
                                    break
                            if ok:
                                return True
    return False

fs = survivors()
for name,ll in layouts.items():
    print("\n", name, flush=True)
    stats = Counter()
    for rs,comps,deg in fs:
        ok4, mix4 = [], []
        for v,d in enumerate(deg):
            if d != 1:
                continue
            t,p,x = (rs,ll,v) if v < 7 else (tr(rs),tr(ll),v-7)
            pure = local_q4(t,p,x,False)
            mixed = bool(proj[p]) and local_q4(t,p,x,True)
            stats[pure,mixed] += 1
            if pure or mixed:
                ok4.append(v)
            if mixed:
                mix4.append(v)
        excess = max(sum((2 if v in ok4 else 3) for v in c if deg[v] == 1)
                     -(10-len(c)) for c in comps)
        print(rs, "possible q=4 leaves",ok4,"mixed",mix4,
              "max component budget excess",excess,flush=True)
        stats["excluded" if excess > 0 else "unresolved locally"] += 1
    print("relaxed local test:",dict(stats),flush=True)
```

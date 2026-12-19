```python
import base64, itertools, json, zlib
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length() - 1
        m ^= t

def subs(m):
    s = m
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & m

# Generate side-colored trees; rooting at a marked row also identifies its orbit.
trees = defaultdict(list)
for n in range(1, 12):
    gs = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    for g in gs:
        color = nx.algorithms.bipartite.color(g)
        seen = set()
        for side in (0, 1):
            rows = [v for v in g if color[v] == side]
            cols = [v for v in g if color[v] != side]
            if len(rows) > 6 or len(cols) > 7:
                continue
            def key(v, parent):
                return ("R" if color[v] == side else "C") + "(" + "".join(
                    sorted(key(w, v) for w in g[v] if w != parent)) + ")"
            canon = min(key(v, None) for v in g)
            if canon in seen:
                continue
            seen.add(canon)
            masks = tuple(sum(1 << j for j, c in enumerate(cols) if g.has_edge(r, c))
                          for r in rows)
            trees[n].append((len(rows), len(cols), masks, tuple(key(v, None) for v in rows)))

def forests():
    for a in range(1, 5):
        for b in range(a, (13-a)//2 + 1):
            c = 13-a-b
            for i, t in enumerate(trees[a]):
                for j, u in enumerate(trees[b]):
                    if a == b and j < i:
                        continue
                    for k, v in enumerate(trees[c]):
                        if b == c and k < j or t[0]+u[0]+v[0] != 6:
                            continue
                        f, keys, off = [], [], 0
                        for comp in (t, u, v):
                            f.extend(m << off for m in comp[2])
                            keys.extend(comp[3])
                            off += comp[1]
                        assert off == 7 and sum(m.bit_count() for m in f) == 10
                        yield tuple(f), tuple(i for i in range(6) if keys.index(keys[i]) == i)

@lru_cache(None)
def low_need(inside, outside, b):
    # Minimum number of distinguished (mixed-degree 3) low vertices in a
    # b-set forbidden to all 'inside' high vertices. The others have degree 4.
    # Exact capacitated Hall test for this one mixed block, without its matching.
    n = len(inside) + len(outside)
    if b + len(inside) > n:  # mixed perfect matching is necessary
        return 9
    si = [0]
    so = [0]
    for v in inside:
        si.append(si[-1]+v)
    for v in outside:
        so.append(so[-1]+v)
    for d in range(max(0, b-(n-3)), min(3,b)+1):
        good = True
        for i, x in enumerate(si):
            for j, y in enumerate(so):
                cap = (d*min(3,j) + (b-d)*min(4,j)
                       + (3-d)*min(3,i+j) + (n-3-b+d)*min(4,i+j))
                if x+y > cap:
                    good = False
                    break
            if not good:
                break
        if good:
            return d
    return 9

def side_info(f, degrees):
    n = len(f)
    mixed = [d-m.bit_count() for d,m in zip(degrees,f)]
    if not all(1 <= d <= n for d in mixed):
        return None
    unions, needs, limits = [], [], []
    for h in range(1 << n):
        union = 0
        for i in bits(h):
            union |= f[i]
        unions.append(union)
        ins = tuple(sorted((mixed[i] for i in bits(h)), reverse=True))
        out = tuple(sorted((mixed[i] for i in bits(((1<<n)-1)^h)), reverse=True))
        limit = n
        if h:
            # Hall expansion for every nonempty high subset of h.
            limit = min([n + union.bit_count() - h.bit_count() - 3]
                        + [limits[h^(1<<i)] for i in bits(h)])
        limits.append(limit)
        needs.append(tuple(low_need(ins, out, b) if b <= limit else 9 for b in range(n+1)))
    return (unions,needs) if limits[-1] >= 0 and needs[0][0] == 0 else None

def analyze(f, mark):
    ft = tuple(sum(1<<i for i in range(6) if f[i] >> j & 1) for j in range(7))
    adj = [tuple(j+6 for j in bits(m)) for m in f] + [tuple(bits(m)) for m in ft]
    def branch(v, p):
        ans = 1<<v
        for w in adj[v]:
            if w != p:
                ans |= branch(w,v)
        return ans
    # A component with t vertices has slack 9-t, less 1 if marked.
    roots = []
    visited = 0
    for v in range(13):
        if not (visited >> v & 1):
            comp = branch(v,-1)
            if comp.bit_count() + ((comp>>mark)&1) > 9:
                return "component"
            visited |= comp
            roots.append(v)
    deg = [5+(i==mark) for i in range(6)]
    ri = side_info(f,deg)
    ci = side_info(ft,[5]*7)
    if ri is None or ci is None:
        return "degrees"
    ru,rneed = ri
    cu,cneed = ci
    opts, bounds = {}, {}
    for i, row in enumerate(f):
        for j in bits(row):
            l = branch(i,j+6)
            r = branch(j+6,i)
            # b=|B| spends b-1 at the row and 10-b at the column.
            bounds[i,j] = (1+r.bit_count()+((r>>mark)&1),
                           10-l.bit_count()-((l>>mark)&1))
            opts[i,j] = []
    for h in range(1,64):
        nh = h.bit_count()
        for j in bits(ru[h]):
            hp = h & ft[j]
            if hp.bit_count() != 1:
                continue
            i = hp.bit_length()-1
            lb,ub = bounds[i,j]
            for extra in subs(127 ^ ru[h]):
                t = extra | (1<<j)
                nt = t.bit_count()
                for bl in range(max(0,lb-nt,11-nh-nt-7), min(6,ub-nt,11-nh-nt)+1):
                    al = 11-nh-nt-bl
                    # The three low-low pairs are fixed as (s,s), s=0,1,2.
                    if rneed[h][bl] + cneed[t][al] > 3:
                        continue
                    # N(A-x)=complement(B), and N(B-y)=complement(A),
                    # by expansion and |A|+|B|=11. Both differences are nonempty.
                    if not al and (127^t) & ~ru[h^hp]:
                        continue
                    if not bl and (63^h) & ~cu[extra]:
                        continue
                    if nh == 1 and 6-bl > min(3,al):
                        continue
                    if nt == 1 and 7-al > min(3,bl):
                        continue
                    opts[i,j].append((h,t,al,bl))
    if not all(opts.values()):
        return "individual"
    # Exact tree DP on the projected witnesses. At a common column the high
    # row sets are disjoint, and the low row counts spend distinct nonneighbors;
    # transpose these conditions at a common row. Forgetting low identities is
    # a relaxation, so failure is conclusive.
    def message(v,p):
        row = v < 6
        cap = (6-deg[v]+len(adj[v])) if row else (7-5+len(adj[v]))
        state = {0:0}
        for w in adj[v]:
            if w == p:
                continue
            child = message(w,v)
            new = {}
            for h,c in state.items():
                for t,b in child.items():
                    if not h&t and c+b <= cap and c+b < new.get(h|t,99):
                        new[h|t] = c+b
            state = new
            if not state:
                return {}
        if p == -1:
            return state
        e = (v,p-6) if row else (p,v-6)
        result = {}
        for h,t,al,bl in opts[e]:
            own,cost,other,othercost = (t,bl,h,al) if row else (h,al,t,bl)
            if othercost >= result.get(other,99):
                continue
            if any(not own & used and cost+c <= cap for used,c in state.items()):
                result[other] = othercost
        return result
    return "projected_survivor" if all(message(v,-1) for v in roots) else "joint"

stats = Counter()
survivors = []
for f, marks in forests():
    stats["forests"] += 1
    for m in marks:
        stats["marked"] += 1
        result = analyze(f,m)
        stats[result] += 1
        if result == "projected_survivor":
            survivors.append((f,m))
print("Counts (rejection stages are exclusive):", dict(stats))
print("Projected survivors, zlib+base85 JSON of [six row masks, marked row]:",
      base64.b85encode(zlib.compress(json.dumps(survivors,separators=(",",":")).encode(),9)).decode())
```

```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, groupby, product
from math import comb, factorial, prod

import networkx as nx
import numpy as np

# Audit coverage without imposing either the component-order or leaf-count sieve.
profiles = [(7, 8, 12), (7, 8, 13), (6, 9, 13)]
types = []
buckets = defaultdict(list)
seen = set()

def root_code(T, col, v, parent):
    children = [root_code(T, col, w, v) for w in T[v] if w != parent]
    keys = sorted(k for k, _ in children)
    aut = prod(a for _, a in children) * prod(factorial(n) for n in Counter(keys).values())
    return str(col[v]) + "(" + "".join(keys) + ")", aut

def integer_pack(T, col):
    # For each parent edge propagate the interval of possible |X|. Child
    # subtrees are independent. |Y|=13-|X|, so every node needs just one
    # extreme of each child interval. A singleton component has no obligations.
    def visit(v, parent):
        child = [visit(w, v) for w in T[v] if w != parent]
        if any(c is None for c in child):
            return None
        d = len(T[v])
        cap = 14 - max(0, 4-d)
        if parent is None:
            load = sum(lo if col[v] == 0 else 13-hi for lo, hi in child)
            return () if load <= cap else None
        u, t = (v, parent) if col[v] == 1 else (parent, v)
        lo, hi = 2 + (len(T[u]) == 1), 11 - (len(T[t]) == 1)
        if col[v] == 0:
            hi = min(hi, cap - sum(x for x, _ in child))
        else:
            lo = max(lo, 13-cap + sum(13-y for _, y in child))
        return (lo, hi) if lo <= hi else None
    return visit(next(iter(T)), None) is not None

for m in range(1, 15):
    for T in ([nx.empty_graph(1)] if m == 1 else nx.nonisomorphic_trees(m)):
        orig = nx.bipartite.color(T)
        centers = nx.center(T)
        for flip in range(2):
            col = {v: s ^ flip for v, s in orig.items()}
            a = sum(x == 0 for x in col.values())
            b = m-a
            if a > 7 or b > 9:
                continue
            if len(centers) == 1:
                k, aut = root_code(T, col, centers[0], None)
                key = ("one", k)
            else:
                x, y = centers
                s, A = root_code(T, col, x, y)
                t, B = root_code(T, col, y, x)
                key = ("two", *sorted((s, t)))
                aut = A*B  # the two central vertices have opposite colors
            if key in seen:
                continue
            seen.add(key)
            ex = [sum(max(0, len(T[v])-4) for v in T if col[v] == j) for j in (0, 1)]
            old_bound = (m == 1 or (m + sum(d == 1 for _, d in T.degree()) <= 11
                                    and max(a, b) <= 5))
            buckets[a,b].append(len(types))
            types.append((aut, integer_pack(T,col), *ex, old_bound))

@lru_cache(None)
def labeled(p, q, c):
    if not c:
        return int(p == q == 0)
    if p+q < c:
        return 0
    ans = 0
    for a in range(p+1):
        for b in range(q+1):
            if a+b == 1:
                tree_count = 1
            elif a and b:
                tree_count = a**(b-1) * b**(a-1)
            else:
                continue
            if p:
                choose = comb(p-1, a-1)*comb(q, b) if a else 0
            else:
                choose = comb(q-1, b-1) if b else 0
            ans += choose*tree_count*labeled(p-a,q-b,c-1)
    return ans

for p,q,h in profiles:
    raw = raw_weight = local = packed_weight = discarded_by_old_bounds = 0
    for parts in combinations_with_replacement(sorted(buckets), 15-h):
        if sum(a for a,b in parts) != p or sum(b for a,b in parts) != q:
            continue
        pools = [combinations_with_replacement(buckets[key], len(list(group)))
                 for key,group in groupby(parts)]
        for groups in product(*pools):
            ff = sum(groups, ())
            aut = prod(types[i][0] for i in ff) * prod(factorial(n) for n in Counter(ff).values())
            weight, rem = divmod(factorial(p)*factorial(q), aut)
            assert rem == 0
            raw += 1
            raw_weight += weight
            if (not all(types[i][1] for i in ff)
                or sum(types[i][2] for i in ff) > h-4-p
                or sum(types[i][3] for i in ff) > h-4-q):
                continue
            local += 1
            packed_weight += weight
            discarded_by_old_bounds += not all(types[i][4] for i in ff)
    assert raw_weight == labeled(p,q,15-h)
    assert local == {(7,12):343,(7,13):52,(6,13):24}[p,h]
    assert discarded_by_old_bounds == 0
    print((p,q,4,h), "all forest types",raw,"labeled (Cayley cross-check)",raw_weight,
          "size-packed types",local,"size-packed labeled",packed_weight,
          "size-packed types lost to component bounds",discarded_by_old_bounds,flush=True)

# Check the path/fork inference directly over all 859,950 ordered cuts:
# for W and Z nonempty, use only upper bounds on their neighborhoods, with
# all possible non-light internal arcs available subject to the witness cut.
T = np.arange(1<<15, dtype=np.int32)
pc = np.array([i.bit_count() for i in range(1<<15)], dtype=np.int16)
shapes = {"path":((0,0),(0,1),(1,1),(2,2)),
          "tail-fork":((0,0),(0,1),(1,2),(2,3)),
          "head-fork":((0,0),(1,0),(2,1),(3,2)),
          "matching":((0,0),(1,1),(2,2),(3,3))}
for p in (7,6):
    P = (1<<p)-1
    counts = {name:[0,0,0] for name in shapes}
    scanned = 0
    for i,j in combinations(range(15),2):
        s = (1<<i)|(1<<j)
        rem = 32767^s
        x = T[((T&s)==0)&(T!=0)&(T!=rem)]
        y = rem^x
        scanned += len(x)
        w,z = x&P,y>>p
        sp = (s&P).bit_count()
        for name,edges in shapes.items():
            dest = np.zeros_like(w)
            source = np.zeros_like(z)
            for a,b in edges:
                dest |= ((w>>a)&1)<<b
                source |= ((z>>b)&1)<<a
            ok = ((w!=0)&(z!=0)&((dest&z)==0)&(pc[dest]+sp>=3)&(pc[source]+2-sp>=3))
            if name == "path":
                assert not np.any(ok)
            if name == "tail-fork":
                assert not np.any(ok & ((w&1)==0))
            if name == "head-fork":
                assert not np.any(ok & ((z&1)==0))
            counts[name][sp] += int(np.count_nonzero(ok))
    assert scanned == 859950
    print("p",p,"light-only mixed cuts by |S intersect P|=0,1,2",counts,flush=True)
```

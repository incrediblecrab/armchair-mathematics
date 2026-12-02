```python
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import factorial, prod

def certificate(k, a, b, tree):
    d = k + 1
    V = range(2*d)
    arcs = {(i, j) for i in range(d) for j in range(d)
            if i != j and not (i < k and a[i] == j)}
    arcs |= {(d+i, d+j) for i in range(d) for j in range(d)
             if i != j and not (j < k and b[j] == i)}
    arcs |= {(i, d+i) for i in range(k)}
    arcs |= {(d+i, j) for i in range(d) for j in range(d)
             if tree >> (d*i+j) & 1}
    arcs = sorted(arcs)
    deg = [(sum(v == i for u,v in arcs), sum(u == i for u,v in arcs)) for i in V]
    assert all(min(p) == k and max(p) == k+1 for p in deg)
    print("HIT vertices", list(V), "arcs", arcs, "degrees (in,out)", deg)

    def walk(root, S, reverse=False, omit=None):
        seen, queue, edges = {root}, [root], []
        for u in queue:
            for e in arcs:
                x,y = e[::-1] if reverse else e
                if x == u and y not in S and y not in seen and e != omit:
                    seen.add(y)
                    queue.append(y)
                    edges.append(e)
        return seen, edges

    deletions = [S for s in range(k) for S in combinations(V, s)]
    for S in deletions:
        root = next(i for i in V if i not in S)
        f, ft = walk(root, S)
        r, rt = walk(root, S, True)
        assert f == r == set(V).difference(S)
        print("S", S, "root", root, "out-tree", ft, "in-tree", rt)
    for e in arcs:
        u,v = e
        S = next(S for S in deletions if u not in S and v not in S
                 and v not in walk(u, S, omit=e)[0])
        print("critical arc", e, "separator", S)

def run(k):
    d = k+1
    n = 2*d
    full = (1 << n)-1
    side = (1 << d)-1
    matched = (1 << k)-1
    opts = list(product(*[[j for j in range(d) if j != i] for i in range(k)]))
    index = {a:i for i,a in enumerate(opts)}
    degrees = [tuple(1+a.count(j) for j in range(d)) for a in opts]
    miss_x = [sum(1 << (d*i+j) for i,j in enumerate(a)) for a in opts]
    miss_y = [sum(1 << (d*d+d*j+i) for i,j in enumerate(b)) for b in opts]

    # Each ordered cut (A,C) of D-S is tested. A cut with a fixed matching
    # arc crossing it cannot witness failure before or after a heavy deletion.
    rect = [[sum(c << (d*i) for i in range(d) if a >> i & 1)
             for c in range(1 << d)] for a in range(1 << d)]
    cuts = set()
    for S in range(full+1):
        if S.bit_count() >= k:
            continue
        rest = full ^ S
        A = (rest-1) & rest
        while A:
            C = rest ^ A
            ax,ay,cx,cy = A & side, A >> d, C & side, C >> d
            if (not (ax & cy & matched)
                and not (ax and cx and ((ax >> k) or cx.bit_count() > 1))
                and not (ay and cy and ((cy >> k) or ay.bit_count() > 1))):
                internal = rect[ax][cx] | (rect[ay][cy] << (d*d))
                cuts.add((internal, rect[ay][cx]))
            A = (A-1) & rest

    @cache
    def trees(rows, cols):
        # Remove a deterministic leaf; enumerate every possible neighbor.
        if sum(rows) == 1:
            return (1 << (d*rows.index(1)+cols.index(1)),)
        ans = []
        if 1 in rows:
            i = rows.index(1)
            neighbors = [(i,j) for j,c in enumerate(cols) if c > 1]
        else:
            j = cols.index(1)
            neighbors = [(i,j) for i,r in enumerate(rows) if r > 1]
        for i,j in neighbors:
            rr,cc = list(rows),list(cols)
            rr[i] -= 1
            cc[j] -= 1
            e = 1 << (d*i+j)
            ans.extend(t | e for t in trees(tuple(rr),tuple(cc)))
        return tuple(ans)

    # Simultaneously relabel matched pairs; reversal plus exchange of sides
    # also preserves the number of critical heavy arcs. Restore orbit weights.
    actions = []
    for perm in permutations(range(k)):
        p = perm + (k,)
        image = []
        for a in opts:
            z = [None]*k
            for i,j in enumerate(a):
                z[p[i]] = p[j]
            image.append(index[tuple(z)])
        actions.append(image)

    seen = set()
    total = reps = 0
    critical_hist = Counter()
    printed_hit = False
    for i,j in product(range(len(opts)), repeat=2):
        if (i,j) in seen:
            continue
        orbit = {(g[i],g[j]) for g in actions}
        orbit |= {(v,u) for u,v in orbit}
        seen.update(orbit)
        weight = len(orbit)
        reps += 1
        missing = miss_x[i] | miss_y[j]
        tests = sorted({h for m,h in cuts if m & missing == m}, key=int.bit_count)
        ts = trees(degrees[j], degrees[i])
        total += weight*len(ts)
        for t in ts:
            critical = 0
            for h in tests:
                crossing = t & h
                if not crossing:
                    break  # D-S itself has an empty directed cut.
                if crossing & (crossing-1) == 0:
                    critical |= crossing
            else:
                c = critical.bit_count()
                critical_hist[c] += weight
                if c == 2*k+1 and not printed_hit:
                    certificate(k, opts[i], opts[j], t)
                    printed_hit = True

    # Independent labeled tree count from the bipartite Prüfer formula.
    half = sum(factorial(k)//prod(factorial(x-1) for x in ds) for ds in degrees)
    assert total == half**2 and len(seen) == k**(2*k)
    strong = sum(critical_hist.values())
    print(dict(k=k, n=n, matching="fixed", omission_pairs=len(seen),
               omission_pair_orbits=reps, degree_compatible_trees_with_omissions=total,
               not_strongly_k_connected=total-strong, strongly_k_connected=strong,
               critical_heavy_histogram=dict(sorted(critical_hist.items())),
               minimally_strongly_k_connected=critical_hist[2*k+1]), flush=True)
    trees.cache_clear()

for k in (3,4):
    run(k)
```

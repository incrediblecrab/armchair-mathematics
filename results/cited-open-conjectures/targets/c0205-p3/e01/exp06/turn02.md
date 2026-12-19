```python
from itertools import permutations, product, combinations
from collections import Counter, defaultdict

# Strengthen the previous test in the same family, at (k,r)=(3,4),(4,5).
# The k port-entry targets in a module must be distinct: deleting them
# otherwise isolates the remaining module vertices using <=k-1 deletions.
# Likewise the k port-exit sources must be distinct.
#
# For r=k+1, the forest bound forces 2r-1 heavy edges and no b->a edges,
# just as for (3,4). The A layer lacks k arcs with distinct heads; the B
# layer lacks k arcs with distinct tails. Their missing row/column counts
# respectively determine the two sides' heavy-tree degrees.
#
# A deleted heavy arc with k disjoint detours wholly inside its own module
# rules out EVERY port permutation at BOTH multiplicities (and all larger
# ones). Compute this certificate first, before resorting to aggregate flow.

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def trans(rows, r):
    return tuple(sum(1 << i for i in range(r) if rows[i] >> j & 1)
                 for j in range(r))

def missing_shapes(r):
    # Label the sole non-entry a_0, and quotient by all relabelings fixing 0.
    orders = [(0,) + p for p in permutations(range(1,r))]
    seen, ans = set(), []
    for src in product(*(tuple(i for i in range(r) if i != j)
                         for j in range(1,r))):
        if src in seen:
            continue
        row = tuple(sum(1 << j for j,s in enumerate(src,1) if s == i)
                    for i in range(r))
        ans.append(row)
        for p in orders:
            q = [0]*(r-1)
            for j,s in enumerate(src,1):
                q[p[j]-1] = p[s]
            seen.add(tuple(q))
    assert len(seen) == (r-1)**(r-1)
    return ans

def short_pack(adj, left, right):
    # Use all common neighbors on length-two paths. Match the rest
    # across a single arc, giving k internally disjoint paths of length <=3.
    a, b = left & ~right, right & ~left
    if not a:
        return True
    opts = [adj[i] & b for i in bits(a)]
    if not all(opts):
        return False
    opts.sort(key=int.bit_count)
    def match(i, free):
        if i == len(opts):
            return True
        t = opts[i] & free
        while t:
            x = t & -t
            if match(i+1, free ^ x):
                return True
            t ^= x
        return False
    return match(0,b)

def local_flow(adj, u, v, k):
    # Unit-capacity vertex splits and unit-capacity original arcs.
    # Start on u-out and end on v-in, omitting precisely u->v.
    n = len(adj)
    res = [0]*(2*n)
    for i, outs in enumerate(adj):
        res[i] = 1 << (i+n)
        res[i+n] = outs if i != u else outs & ~(1<<v)
    s, t = u+n, v
    for f in range(k):
        parent = [-1]*(2*n)
        parent[s] = s
        unseen = ((1<<(2*n))-1) ^ (1<<s)
        queue = [s]
        for x in queue:
            add = res[x] & unseen
            unseen ^= add
            for y in bits(add):
                parent[y] = x
                queue.append(y)
            if parent[t] >= 0:
                break
        if parent[t] < 0:
            return f
        y = t
        while y != s:
            x = parent[y]
            res[x] ^= 1 << y
            res[y] |= 1 << x
            y = x
    return k

def test(k):
    r, full = k+1, (1<<(k+1))-1
    shapes = missing_shapes(r)
    by_degree = defaultdict(list)
    for rows in shapes:
        by_degree[tuple(1+x.bit_count() for x in rows)].append(rows)
    def digit_sum(mask):
        return sum(1 << (3*j) for j in bits(mask))
    digits = [digit_sum(i) for i in range(full+1)]
    colkeys = {sum(x << (3*j) for j,x in enumerate(d)):d for d in by_degree}
    rowsets = {d: [x for x in range(1,full+1) if x.bit_count()==d]
               for d in range(1,r+1)}
    tally = Counter()
    unresolved = []
    for rd, a_shapes in by_degree.items():
        for h in product(*(rowsets[d] for d in rd)):
            cd = colkeys.get(sum(digits[x] for x in h))
            if cd is None:
                continue
            seen = 1
            while seen != full:
                old = seen
                for x in h:
                    if x & seen:
                        seen |= x
                if old == seen:
                    break
            if seen != full:
                continue
            ht = trans(h,r)
            edges = [(i,j) for i,m in enumerate(h) for j in bits(m)]
            assert len(edges) == 2*r-1
            for ma in a_shapes:
                aout = tuple(((full ^ (1<<i)) & ~ma[i]) | (h[i]<<r)
                             for i in range(r))
                for mb_rev in by_degree[cd]:
                    mb = trans(mb_rev,r)
                    adj = aout + tuple(((full ^ (1<<j)) & ~mb[j]) << r
                                       for j in range(r))
                    bin_ = tuple(ht[j] | (((full ^ (1<<j)) & ~mb_rev[j])<<r)
                                 for j in range(r))
                    tally["local_templates"] += 1
                    if any(short_pack(adj, aout[i] ^ (1<<(r+j)), bin_[j] ^ (1<<i))
                           for i,j in edges):
                        tally["short_detours_reject"] += 1
                    elif any(local_flow(adj,i,r+j,k) == k for i,j in edges):
                        tally["longer_local_detours_reject"] += 1
                    else:
                        tally["needs_ports"] += 1
                        if len(unresolved) < 3:
                            unresolved.append((ma,mb_rev,h))
    print("k,r =",k,r,"missing shapes =",len(shapes),
          "local template counts =",dict(tally),
          "port bijections per template =",__import__("math").factorial(k),
          "first unresolved (ma rows, missing B transpose rows, heavy rows) =",
          unresolved,flush=True)

for k in (3,4):
    test(k)
```

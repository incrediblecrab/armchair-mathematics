```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement as cwr, permutations, product
from math import prod
import hashlib, json, time, zlib, base64

# Self-contained: nothing is read from or left in /tmp.
start = time.monotonic()
sym = [tuple((b + e*i) % 5 for i in range(5)) for e in (-1, 1) for b in range(5)]
survivors = Counter()
digest = hashlib.sha256()

@lru_cache(None)
def histograms(n, anchor, allowed, q):
    assert anchor in allowed
    table = defaultdict(list)
    for word in cwr(allowed, n-1):
        H = [0]*(1 << q)
        H[anchor] = 1
        for b in word:
            H[b] += 1
        col = tuple(sum(H[b] for b in range(1 << q) if b >> x & 1) for x in range(q))
        table[col].append(tuple(H))
    return table

def canonical(w, adj):
    # Merge all nonadjacent twins before canonically labeling the weighted quotient.
    cells = defaultdict(list)
    for i, row in enumerate(adj):
        cells[row].append(i)
    groups = list(cells.values())
    ww = tuple(sum(w[i] for i in g) for g in groups)
    rows = tuple(sum(1 << j for j,h in enumerate(groups) if adj[g[0]] >> h[0] & 1)
                 for g in groups)
    return canon_small(ww, rows)

@lru_cache(None)
def canon_small(w, adj):
    def visit(P):
        while True:
            masks = [sum(1 << v for v in group) for group in P]
            Q = []
            for group in P:
                buckets = defaultdict(list)
                for v in group:
                    buckets[tuple((adj[v] & m).bit_count() for m in masks)].append(v)
                Q.extend(buckets[k] for k in sorted(buckets))
            if len(Q) == len(P):
                break
            P = Q
        if len(P) == len(w):
            order = [g[0] for g in P]
            return (tuple(w[v] for v in order),
                    tuple(sum(1 << j for j,u in enumerate(order) if adj[v] >> u & 1)
                          for v in order))
        i = min((i for i,g in enumerate(P) if len(g)>1), key=lambda i: len(P[i]))
        g = P[i]
        return min(visit(P[:i] + [[v], [u for u in g if u != v]] + P[i+1:]) for v in g)
    return visit([[i for i in range(len(w)) if w[i] == n] for n in sorted(set(w))])

def examine(H, edges, q, stats):
    sig = [(i,b) for i in range(5) for b,v in enumerate(H[i]) if v]
    m = len(sig)
    w = tuple(H[i][b] for i,b in sig) + (1,)*q
    adj = [0]*len(w)
    def link(u,v):
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    for u,(i,b) in enumerate(sig):
        for v,(j,c) in enumerate(sig[:u]):
            if (i-j)%5 in (1,4) and not b & c:
                link(u,v)
        for x in range(q):
            if b >> x & 1:
                link(u,m+x)
    for x,y in edges:
        link(m+x,m+y)
    V = range(len(w))
    deg = [sum(w[v] for v in V if row >> v & 1) for row in adj]
    if sum(c*d for c,d in zip(w,deg)) < 420:
        stats["reject_edges"] += 1
        return
    if max(deg) > 13:
        stats["reject_degree"] += 1
        return
    for u in V:
        if w[u] > 1 and not adj[u]:
            stats["reject_maximality"] += 1
            return
        for v in range(u):
            if adj[u] >> v & 1:
                assert not (adj[u] & adj[v])
            elif not (adj[u] & adj[v]):
                stats["reject_maximality"] += 1
                return
    def independent(avail, need):
        if need <= 0:
            return True
        if sum(w[v] for v in V if avail >> v & 1) < need:
            return False
        while avail:
            bit = avail & -avail
            v = bit.bit_length()-1
            avail ^= bit
            if independent(avail & ~adj[v], need-w[v]):
                return True
        return False
    if independent((1 << len(w))-1,14):
        stats["reject_alpha"] += 1
        return
    key = canonical(w,adj)
    survivors[key] += 1
    stats["accepted"] += 1
    digest.update((repr((H,edges,key))+"\n").encode("ascii"))

def run_config(a, d, s, edges, stats):
    q = len(a)
    h = tuple(s[i-1]+s[(i+1)%5] for i in range(5))
    base = sum(s[i]*s[i-1] for i in range(5))
    budget = base+13*q-len(edges)-210
    if budget < 0:
        return
    A = tuple(sum(1 << x for x in range(q) if a[x] == i) for i in range(5))
    allowed = [tuple(b for b in range(1 << q) if not b & (A[i-1] | A[(i+1)%5])
                     and all(not (b >> x & 1 and b >> y & 1) for x,y in edges))
               for i in range(5)]
    profiles = []
    for x in range(q):
        friends = [v if u==x else u for u,v in edges if x in (u,v)]
        friend_anchors = {a[y] for y in friends}
        cap = [[max((b.bit_count() for b in allowed[i] if (b >> x & 1) == t),default=-1)
                for t in (0,1)] for i in range(5)]
        ab = [int(a[x]==i) for i in range(5)]
        ranges = [range(ab[i],ab[i]+1+(s[i]-1 if cap[i][1]>=0 else 0)) for i in range(5)]
        ok = []
        for p in product(*ranges):
            de = 13-len(friends)-sum(p)
            if not 0 <= de <= 9-sum(d):
                continue
            loss = tuple(p[i-1]*p[i] for i in range(5))
            if sum(loss)+de > budget:
                continue
            near = [p[i-1]+p[(i+1)%5] for i in range(5)]
            if any(h[i]-near[i]+1>13 or
                   (a[x]!=i and near[i]==0 and i not in friend_anchors) for i in range(5)):
                continue
            lb = sum(d)+de
            for i in range(5):
                yes = p[i]-ab[i]
                lb += yes*max(0,13-h[i]+near[i]-cap[i][1])
                lb += (s[i]-1-yes)*max(0,13-h[i]-cap[i][0])
            if lb <= 9:
                ok.append((p,loss,de))
        if not ok:
            return
        profiles.append(ok)
    stats["marginal_records"] += 1
    stats["marginal_products"] += prod(map(len,profiles))
    tables = [histograms(s[i],A[i],allowed[i],q) for i in range(5)]

    @lru_cache(32768)
    def restricted(i, left, col, right):
        lower, upper = [], []
        for b in range(1 << q):
            L = U = 13-h[i]-b.bit_count()
            for j,side in ((i-1,left),((i+1)%5,right)):
                nums = [side[x] for x in range(q) if b >> x & 1]
                L += max(nums,default=0)
                U += min(s[j],sum(nums))
            lower.append(max(0,L))
            upper.append(U)
        return [(H,sum(c*v for c,v in zip(H,lower))) for H in tables[i].get(col,())
                if all(not c or v>=0 for c,v in zip(H,upper))]

    for chosen in product(*profiles):
        de = sum(t[2] for t in chosen)
        if sum(map(max,zip(*(t[1] for t in chosen)))) + de > budget:
            continue
        stats["joint_loss_bound"] += 1
        cols = list(zip(*(t[0] for t in chosen)))
        opts = [restricted(i,cols[i-1],cols[i],cols[(i+1)%5]) for i in range(5)]
        if not all(opts):
            continue
        mins = [min(v for _,v in group) for group in opts]
        slack = 9-de-sum(mins)
        if slack < 0:
            continue
        stats["joint_degree_bound"] += 1
        keep = [[H for H,v in group if v<=slack+mins[i]] for i,group in enumerate(opts)]
        stats["histograms"] += prod(map(len,keep))
        for H in product(*keep):
            examine(H,edges,q,stats)
    restricted.cache_clear()

for z,t in [(0,1),(1,0),(0,2),(1,1),(0,3)]:
    q = z+t
    D = 2*z+t-1
    pairs = list(combinations(range(q),2))
    transforms = list(product(sym,permutations(range(q))))
    seen = set()
    st = Counter()
    for single in cwr(range(5),t):
        a = (-1,)*z + single
        for units in cwr(range(5),D):
            d = tuple(units.count(i) for i in range(5))
            h = tuple(13-d[i]-a.count(i) for i in range(5))
            s = tuple(33-q-h[(i-2)%5]-h[(i+2)%5] for i in range(5))
            assert sum(s)==33-q and all(s[i-1]+s[(i+1)%5]==h[i] for i in range(5))
            if min(s)<1:
                continue
            for em in range(1 << len(pairs)):
                edges = tuple(p for j,p in enumerate(pairs) if em >> j & 1)
                if len(edges)==3 or any(a[x]==a[y]!=-1 for x,y in edges):
                    continue
                tag = (a,d,edges)
                if tag in seen:
                    continue
                for f, perm in transforms:
                    aa,dd = [0]*q,[0]*5
                    for x in range(q):
                        aa[perm[x]] = -1 if a[x]<0 else f[a[x]]
                    for i in range(5):
                        dd[f[i]] = d[i]
                    ee = tuple(sorted(tuple(sorted((perm[x],perm[y]))) for x,y in edges))
                    seen.add((tuple(aa),tuple(dd),ee))
                st["anchor_configurations"] += 1
                run_config(a,d,s,edges,st)
    print("exceptions", (z,t), dict(st), "distinct cumulatively",len(survivors),
          "elapsed",round(time.monotonic()-start,1),flush=True)

graphs = [[w,adj,n] for (w,adj),n in sorted(survivors.items())]
raw = json.dumps(graphs,separators=(",",":")).encode()
print("accepted stream sha256:",digest.hexdigest())
print("quotient list sha256:",hashlib.sha256(raw).hexdigest())
if len(graphs)<=80:
    print("quotients [weights, red adjacency bit rows, accepted multiplicity]:",raw.decode())
else:
    print("zlib/base85 quotient list:",base64.b85encode(zlib.compress(raw,9)).decode())
```

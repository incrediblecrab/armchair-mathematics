```python
from pathlib import Path
import gzip, json, hashlib, time

root = Path("/tmp/mc3-ap14-pentagon-ogv8wy6j")
src = r'''
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import prod

@lru_cache(None)
def histograms(n, anchor, allowed, q):
    # The anchor contributes once; only the other n-1 signatures are free.
    groups = defaultdict(list)
    for word in combinations_with_replacement(allowed, n-1):
        H = [0]*(1 << q)
        H[anchor] = 1
        for b in word:
            H[b] += 1
        column = tuple(sum(H[b] for b in range(1 << q) if b >> x & 1)
                       for x in range(q))
        groups[column].append(tuple(H))
    return groups

def local_data(r):
    a, s, edges = r["a"], r["s"], r["edges"]
    q = len(a)
    A = [sum(1 << x for x in range(q) if a[x] == i) for i in range(5)]
    independent = [b for b in range(1 << q)
                   if all(not ((b >> x & 1) and (b >> y & 1)) for x,y in edges)]
    allowed = [tuple(b for b in independent if not (b & (A[(i-1)%5] | A[(i+1)%5])))
               for i in range(5)]
    return [histograms(s[i], A[i], allowed[i], q) for i in range(5)]

def joints(r, stats):
    a, s, edges = r["a"], r["s"], r["edges"]
    q = len(a)
    h = [s[(i-1)%5]+s[(i+1)%5] for i in range(5)]
    base = sum(s[i]*s[(i+1)%5] for i in range(5))
    tables = local_data(r)
    sizes = [sum(v) for group in r["profiles"] for v in group]
    for ids in product(*(range(len(g)) for g in r["profiles"])):
        P = tuple(r["profiles"][x][j] for x,j in enumerate(ids))
        budget = base + sum(map(sum, P)) + len(edges) - 210
        if sum(max(p[i]*p[(i+1)%5] for p in P) for i in range(5)) > budget:
            continue
        stats["loss_bound"] += 1
        cols = list(zip(*P))
        options = [tables[i].get(cols[i], ()) for i in range(5)]
        if not all(options):
            continue
        stats["realizable_marginals"] += 1
        deltaE = 13*q - 2*len(edges) - sum(map(sum, P))
        assert deltaE >= 0
        mins = []
        restricted = []
        for i in range(5):
            # For a vertex of signature b the losses on side j are the
            # union of the neighbour sets of x in b within type j.
            lo, hi = [], []
            for b in range(1 << q):
                L = U = 0
                for j in ((i-1)%5,(i+1)%5):
                    nums = [P[x][j] for x in range(q) if b >> x & 1]
                    L += max(nums, default=0)
                    U += min(s[j], sum(nums))
                lo.append(max(0, 13-h[i]-b.bit_count()+L))
                hi.append(13-h[i]-b.bit_count()+U)
            keep = []
            for H in options[i]:
                if any(c and v < 0 for c,v in zip(H,hi)):
                    continue
                deficit = sum(c*v for c,v in zip(H,lo))
                if deficit <= 9-deltaE:
                    keep.append((H,deficit))
            if not keep:
                break
            restricted.append(keep)
            mins.append(min(v for _,v in keep))
        if len(mins) != 5 or sum(mins)+deltaE > 9:
            continue
        room = 9-deltaE-sum(mins)
        opts = [[H for H,v in group if v <= room+mins[i]]
                for i,group in enumerate(restricted)]
        stats["degree_bound"] += 1
        stats["histogram_products"] += prod(map(len,opts))
        yield ids, opts

def actual(r, Hs):
    q = len(r["a"])
    sig = [(i,b) for i in range(5) for b,c in enumerate(Hs[i]) if c]
    w = [Hs[i][b] for i,b in sig] + [1]*q
    m = len(sig)
    adj = [0]*(m+q)
    def hook(x,y):
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    for u,(i,b) in enumerate(sig):
        for v,(j,c) in enumerate(sig[:u]):
            if (i-j)%5 in (1,4) and not b & c:
                hook(u,v)
        for x in range(q):
            if b >> x & 1:
                hook(u,m+x)
    for x,y in r["edges"]:
        hook(m+x,m+y)
    return w,adj

def classify(w, adj):
    # All vertices in a signature cell form an independent twin class.
    J = range(len(w))
    E2 = sum(c*sum(w[j] for j in J if row >> j & 1) for c,row in zip(w,adj))
    if E2 < 420: return "edge_count"
    if any(sum(w[j] for j in J if row >> j & 1) > 13 for row in adj): return "degree"
    for i in J:
        assert all(not (adj[i] & adj[j]) for j in J if adj[i] >> j & 1)
        if w[i] > 1 and not adj[i]: return "not_maximal"
        if any(not (adj[i] >> j & 1) and not (adj[i] & adj[j]) for j in range(i)):
            return "not_maximal"
    def large(avail, need):
        if need <= 0: return True
        if sum(w[j] for j in J if avail >> j & 1) < need: return False
        while avail:
            bit = avail & -avail
            i = bit.bit_length()-1
            avail ^= bit
            if large(avail & ~adj[i], need-w[i]): return True
        return False
    if large((1 << len(w))-1,14): return "independence"
    return "pass"
'''
(root/"joint.py").write_text(src)
ns = {}
exec(src,ns)
with gzip.open(root/"marginals.json.gz","rt") as f:
    rows = json.load(f)
from collections import Counter
from itertools import product
t0 = time.monotonic()
stats = Counter()
accepted = []
for ri,r in enumerate(rows):
    for ids,opts in ns["joints"](r,stats):
        for Hs in product(*opts):
            w,adj = ns["actual"](r,Hs)
            result = ns["classify"](w,adj)
            stats[result] += 1
            if result == "pass":
                accepted.append([ri,ids,Hs,w,adj])
    if ri in (0,9,19,30):
        print("rows completed", ri+1, "seconds", round(time.monotonic()-t0,1),
              "histograms",stats["histogram_products"],"accepted",len(accepted), flush=True)
data = json.dumps(accepted,separators=(",",":")).encode()
(root/"accepted.json.gz").write_bytes(gzip.compress(data,mtime=0))
print(dict(stats))
print("accepted by marginal record:", sorted(Counter(v[0] for v in accepted).items()))
print("accepted JSON sha256", hashlib.sha256(data).hexdigest())
```

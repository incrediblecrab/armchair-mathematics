```python
from itertools import combinations, permutations, product
from functools import cache
from collections import Counter
import numpy as np

# Remove the cycling assumption. L=U+B has only 10 vertices outside it,
# so every u in U needs degree >=4 in L. Its internal shore degree is <=4.
# Keep all internal edges, trim only u--B edges until each u has degree 4,
# and discard B--B edges. A six-matching in this smaller graph suffices.
# No degree constraint on B is imposed for the lower bound.

def shore_types(q):
    pairs = list(combinations(range(q), 2))
    eid = {e:i for i,e in enumerate(pairs)}
    perms = list(permutations(range(q)))
    seen = set()
    types = []
    for g in range(1 << len(pairs)):
        if g in seen:
            continue
        edges = [e for i,e in enumerate(pairs) if g >> i & 1]
        images = [sum(1 << eid[tuple(sorted((p[x],p[y])))] for x,y in edges)
                  for p in perms]
        seen.update(images)
        deg = [sum(v in e for e in edges) for v in range(q)]
        if min(deg) < 1:
            continue
        aut = [p for p,h in zip(perms,images) if h == g]
        options = [[b for b in range(8) if b.bit_count() == 4-d] for d in deg]
        done = set()
        for b in product(*options):
            if b in done:
                continue
            orbit = {tuple(b[v] for v in p) for p in aut}
            done.update(orbit)
            weight = len(set(images)) * len(orbit)
            types.append((tuple(edges), b, weight))
    return types

small, large = shore_types(3), shore_types(5)
print("trimmed types modulo within-shore permutations (B labelled), and labelled counts:",
      [(len(ts), sum(t[2] for t in ts)) for ts in (small,large)])

def profile(t):
    es, b, _ = t
    q = len(b)
    adj = [0]*(q+3)
    for x,y in list(es) + [(x,q+j) for x in range(q) for j in range(3) if b[x]>>j&1]:
        adj[x] |= 1<<y
        adj[y] |= 1<<x
    @cache
    def pm(s):
        if not s:
            return 1
        bit = s & -s
        r = s ^ bit
        a = adj[bit.bit_length()-1] & r
        total = 0
        while a:
            z = a & -a
            total += pm(r ^ z)
            a ^= z
        return total
    # Row h removes shore vertices; column k assigns those barrier vertices to this shore.
    return [[pm((((1<<q)-1)^h) | (k<<q)) for k in range(8)] for h in range(1<<q)]

sp = np.array([profile(t) for t in small], dtype=np.int64)
lp = np.ascontiguousarray(np.array([profile(t) for t in large], dtype=np.int64).transpose(1,2,0))
weights = np.array([t[2] for t in large], dtype=np.int64)
degrees = lambda t: np.array([sum(b>>j&1 for b in t[1]) for j in range(3)])
ldeg = np.array([degrees(t) for t in large])
pairs = list(combinations(range(14),2))
plans = []
for x,y in pairs:
    r = (1<<x) | (1<<y)
    ha, hd, hf, avail = r&7, (r>>3)&7, (r>>6)&31, 7^(r>>11)
    parts = []
    for a,d in product(range(8),repeat=2):
        if a&d or (a|d)&~avail:
            continue
        f = avail^a^d
        if any((n-h.bit_count()+k.bit_count())%2 for n,h,k in
               [(3,ha,a),(3,hd,d),(5,hf,f)]):
            continue
        parts.append((a,d,f))
    plans.append((ha,hd,hf,parts))

best = [None,None]
records = [None,None]
hist = Counter()
for i,ta in enumerate(small):
    for j in range(i,len(small)):
        td = small[j]
        cnt = np.zeros((len(pairs),len(large)),dtype=np.int64)
        for row,(ha,hd,hf,parts) in enumerate(plans):
            for a,d,f in parts:
                c = sp[i,ha,a]*sp[j,hd,d]
                if c:
                    cnt[row] += c*lp[hf,f]
        asym = np.count_nonzero(cnt,axis=0)
        totals = cnt.sum(axis=0)
        for val in np.unique(asym):
            hist[int(val)] += int(weights[asym==val].sum())*ta[2]*td[2]*(1 if i==j else 2)
        liftable = np.all(ldeg + degrees(ta) + degrees(td) >= 4,axis=1)
        for k,indices in enumerate([np.arange(len(large)), np.flatnonzero(liftable)]):
            if not len(indices):
                continue
            p = indices[np.lexsort((totals[indices],asym[indices]))[0]]
            key = int(asym[p]), int(totals[p])
            if best[k] is None or key < best[k]:
                best[k] = key
                records[k] = ta,td,large[p],cnt[:,p].copy()
print("labelled trimmed graphs, survivors, min/max asymmetric pairs among 91:",
      sum(hist.values()), hist[0], min(hist), max(hist))
print("lex minima (asymmetric pairs, six-matchings), unrestricted and liftable:", best)
assert sum(hist.values()) == sum(t[2] for t in small)**2 * int(weights.sum())

ta,td,tf,col = records[1]
inside = []
for off,t in [(0,ta),(3,td),(6,tf)]:
    inside.extend((off+x,off+y) for x,y in t[0])
    inside.extend((off+x,11+h) for x,b in enumerate(t[1]) for h in range(3) if b>>h&1)
adj = [0]*24
for x,y in combinations(range(24),2):
    if y<14:
        ok = (x,y) in inside
    else:
        ok = x<14 or 18<=x<y<=20 or 21<=x<y<=23
    if ok:
        adj[x] |= 1<<y
        adj[y] |= 1<<x

@cache
def pm(s):
    if not s:
        return 1
    v = s & -s
    r = s ^ v
    a = adj[v.bit_length()-1] & r
    n = 0
    while a:
        z = a & -a
        n += pm(r^z)
        a ^= z
    return n

for n,(x,y) in enumerate(pairs):
    s = ((1<<14)-1) ^ (1<<x) ^ (1<<y)
    assert pm(s) == col[n] and pm(((1<<24)-1)^s) == 0
n = int(np.flatnonzero(col)[0])
print("extremal lift: inside L edges", sorted(inside), "; all allowed outside present")
print("delta, omitted pair L\\S, P(S), P(Sc):",
      min(a.bit_count() for a in adj), pairs[n], int(col[n]), 0)
```

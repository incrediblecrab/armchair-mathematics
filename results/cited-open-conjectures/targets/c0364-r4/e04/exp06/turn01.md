```python
from itertools import permutations, product, combinations_with_replacement as cwr
from functools import cache, lru_cache
from collections import Counter
from pathlib import Path
from time import monotonic
import gzip, json, tempfile
import numpy as np
from scipy.sparse import csr_matrix

start = monotonic()
out = Path(tempfile.mkdtemp(prefix="ktt7-"))
print("data directory:", out, flush=True)

def partitions(n, cap, rows):
    if n == 0:
        yield ()
    elif rows:
        for a in range(min(n, cap), (n + rows - 1)//rows - 1, -1):
            for q in partitions(n-a, a, rows-1):
                yield (a,) + q

P = [list(partitions(n, n, 7)) for n in range(29)]
A = [np.array([p + (0,)*(7-len(p)) for p in ps], dtype=np.int16) for ps in P]
nonrect = [np.array([len(set(p)) > 1 for p in ps]) for ps in P]

@cache
def strip(n, t):
    # Rows are outer shapes, columns inner shapes; entry 1 means horizontal strip.
    a, b = A[n], A[n-t]
    ok = np.ones((len(a), len(b)), dtype=bool)
    for i in range(7):
        ok &= a[:, i, None] >= b[:, i]
        if i < 6:
            ok &= b[:, i] >= a[:, i+1, None]
    return csr_matrix(ok, dtype=np.int64)

@cache
def column(w):
    if not w:
        return np.ones(1, dtype=np.int64)
    return strip(sum(w), w[-1]) @ column(w[:-1])

def boundaries(blocks):
    # A block is (row length, overlap, row length, overlap, ...).
    rows, ov = [], []
    for b in blocks:
        if rows:
            ov.append(0)
        rows.extend(b[::2])
        ov.extend(b[1::2])
    la, nu = [0]*len(rows), [0]*len(rows)
    nu[-1] = rows[-1]
    for i in reversed(range(len(rows)-1)):
        la[i] = nu[i+1] - ov[i]
        nu[i] = la[i] + rows[i]
    return tuple(la), tuple(nu)

@cache
def local(b, m):
    la, nu = boundaries((b,))
    terms = []
    for pi in permutations(range(len(la))):
        w = tuple(m*(nu[i]-la[j])+j-i for i,j in enumerate(pi))
        if min(w) >= 0:
            inv = sum(x > y for i,x in enumerate(pi) for y in pi[i+1:])
            terms.append(((-1)**inv, w))
    return terms

def terms(bs, m):
    ans = []
    for t in product(*(local(b, m) for b in bs)):
        s = 1
        w = []
        for sign, v in t:
            s *= sign
            w.extend(x for x in v if x)
        ans.append((s, tuple(sorted(w, reverse=True))))
    return ans

R = range(1,5)
sing = [(a,) for a in R]
pairs = [(a,o,b) for a in R for b in R if a <= b for o in range(1,a+1)]
triples = []
for a,b,c in product(R, repeat=3):
    for o in range(1,min(a,b)+1):
        for u in range(1,min(b,c)+1):
            t = (a,o,b,u,c)
            if t <= t[::-1]:
                triples.append(t)

def families():
    # Block order does not change the product; rotation of a block preserves
    # its skew Schur function (also transposes its reversed JT matrix).
    for k in (2,3):
        for p in cwr(pairs, k):
            for s in cwr(sing, 7-2*k):
                yield f"{k}pairs", p+s
    for t in triples:
        for s in cwr(sing, 4):
            yield "triple", (t,)+s

base_stats, lengths, worst = {}, {}, {}
basefile = out/"base.jsonl.gz"
with gzip.open(basefile, "wt", compresslevel=2) as f:
    for kind, bs in families():
        n = sum(sum(b[::2]) for b in bs)
        tw = terms(bs, 1)
        v = column(tw[0][1]).copy()
        assert tw[0][0] == 1
        for sign,w in tw[1:]:
            if sign == 1:
                v += column(w)
            else:
                v -= column(w)
        # Each K is <= sqrt(28!), so even eight signed terms fit int64.
        assert v.min() >= 0
        hits = np.flatnonzero((v == 3) & nonrect[n])
        st = base_stats.setdefault(kind, [0,0,0,0])
        st[0] += 1
        st[1] += int(nonrect[n].sum())
        st[2] += bool(len(hits))
        st[3] += len(hits)
        if not len(hits):
            continue
        mus = [P[n][i] for i in hits]
        lengths.setdefault(kind, Counter()).update(map(len, mus))
        f.write(json.dumps([kind, bs, mus], separators=(",",":"))+"\n")
        j = int(hits[np.argmax(column(tw[0][1])[hits])])
        peak = int(column(tw[0][1])[j])
        if kind not in worst or peak > worst[kind][0]:
            worst[kind] = (peak, bs, P[n][j], [s*int(column(w)[j]) for s,w in tw])

print("base [block families, nonrectangular triples, families with hits, hits]:",
      base_stats, flush=True)
print("hit counts by content length:", {k:dict(v) for k,v in lengths.items()}, flush=True)
column.cache_clear()
strip.cache_clear()

@lru_cache(maxsize=350000)
def K(p, w):
    # Scalar strip removal for stretched shapes, with forced cuts at
    # dominance equalities and deletion of full-height columns.
    if not p:
        return int(not w)
    if len(p) > len(w) or p[0] < w[0]:
        return 0
    if len(p) == 1 or p == w:
        return 1
    d = 0
    for j in range(1,len(p)):
        d += p[j-1]-w[j-1]
        if d < 0:
            return 0
        if d == 0:
            return K(p[:j], w[:j])*K(p[j:], w[j:])
    if len(p) == len(w):
        z = p[-1]
        return K(tuple(x-z for x in p if x>z), tuple(x-z for x in w if x>z))
    tail = w[1:]
    pp = p+(0,)
    slacks = []
    slack = 0
    for i,x in enumerate(p):
        slack += x-tail[i]
        slacks.append(slack)
    def rec(i,left,q):
        if i == len(p):
            return K(tuple(x for x in q if x), tail) if left == 0 else 0
        lo = max(0, left-pp[i+1])
        hi = min(left, pp[i]-pp[i+1], slacks[i]-(w[0]-left))
        return sum(rec(i+1,left-z,q+(pp[i]-z,)) for z in range(lo,hi+1))
    return rec(0,w[0],())

def signed(mu, tw, m):
    p = tuple(m*x for x in mu)
    return [s*K(p,w) for s,w in tw]

for k, (peak,bs,mu,v1) in worst.items():
    la,nu = boundaries(bs)
    v2 = signed(mu,terms(bs,2),2)
    print("largest identity term:", k, "blocks", bs, "(lambda,mu,nu)", (la,mu,nu),
          "signed M=1", v1, "signed M=2", v2, "H2", sum(v2), flush=True)

counts = Counter()
finished = True
with gzip.open(basefile,"rt") as src, gzip.open(out/"scale2.jsonl.gz","wt",compresslevel=2) as dst:
    for line in src:
        kind, raw, mus = json.loads(line)
        bs = tuple(map(tuple,raw))
        tw = terms(bs,2)
        vals = []
        for mu in mus:
            a = signed(mu,tw,2)
            h = sum(a)
            counts[kind,h] += 1
            vals.append(h)
            if h not in (5,6):
                la,nu = boundaries(bs)
                print("COUNTEREXAMPLE", (la,mu,nu), "signed M=1", signed(mu,terms(bs,1),1),
                      "signed M=2", a, flush=True)
                raise SystemExit
        dst.write(json.dumps(vals,separators=(",",":"))+"\n")
        if monotonic()-start > 235:
            finished = False
            break
print("H2 totals:", dict(counts), "complete:", finished,
      "seconds:", round(monotonic()-start,1), flush=True)
```

```python
from itertools import permutations, product, accumulate
from collections import Counter
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import json

work = Path(mkdtemp(prefix="ktt_rank9_"))
print("Artifact directory:", str(work), flush=True)

def partitions(blocks):
    for gaps in product(range(1, 5), repeat=len(blocks)-1):
        heights = tuple(sum(gaps[i:]) for i in range(len(blocks)))
        yield tuple(h for b, h in zip(blocks, heights) for _ in range(b))

def hives(lam, mu, nu, cap):
    # H(r,0)=|lambda[:r]|, H(r,r)=|nu[:r]|.
    # H(r,k)-H(r,k-1) counts k's in the first r tableau rows.
    n = len(lam)
    L = (0, *accumulate(lam))
    V = (0, *accumulate(nu))
    assert L[n] + sum(mu) == V[n]
    H = [None] * (n+1)
    H[n] = tuple(L[n] + x for x in (0, *accumulate(mu)))
    out = []

    def layer(r):
        b = H[r+1]
        s = [b[i+1] - b[i] for i in range(r+1)]
        lo, hi = [], []
        for k in range(r+1):
            # Interlacing propagated from the lambda and nu sides.
            a = max(b[k]-lam[r-k], b[k+1]-nu[k])
            z = min(b[k]-lam[r], b[k+1]-nu[r])
            if r+2 <= n:
                # Third rhombus orientation: tableau column strictness.
                z = min(z, b[k]+b[k+1]-H[r+2][k+1])
            if k == 0:
                a, z = max(a, L[r]), min(z, L[r])
            if k == r:
                a, z = max(a, V[r]), min(z, V[r])
            if a > z:
                return
            lo.append(a)
            hi.append(z)
        # Other two rhombus orientations: s[k+1] <= increment <= s[k].
        for k in range(r-1, -1, -1):
            lo[k] = max(lo[k], lo[k+1]-s[k])
            hi[k] = min(hi[k], hi[k+1]-s[k+1])
            if lo[k] > hi[k]:
                return
        if r == 0:
            H[0] = (0,)
            out.append(tuple(H))
            return
        row = [L[r]] + [0]*r

        def fill(i):
            if i > r:
                H[r] = tuple(row)
                layer(r-1)
                return
            start = max(lo[i], row[i-1]+s[i])
            stop = min(hi[i], row[i-1]+s[i-1])
            for val in range(start, stop+1):
                row[i] = val
                fill(i+1)
                if len(out) >= cap:
                    return
        fill(1)
    layer(n-1)
    return out

assert len(hives((2,1,0),(2,1,0),(3,2,1),10)) == 2
assert len(hives((4,2,0),(4,2,0),(6,4,2),10)) == 3

mus = sorted(set(permutations((4,3,2))))
nus = sorted(set(permutations((3,2,2,2))))
ls = list(partitions((3,3,3)))
stats = Counter()
start = monotonic()
example = None
with (work/"base3.jsonl").open("x") as f:
    for mb in mus:
        for vb in nus:
            vs = [(v, sum(v)) for v in partitions(vb)]
            local = Counter()
            for l, m in product(ls, partitions(mb)):
                size = sum(l)+sum(m)
                # Weyl's necessary inequalities, in both directions.
                upper = tuple(min(l[i]+m[j-i] for i in range(j+1)) for j in range(9))
                lower = tuple(max(l[i]+m[j+8-i] for i in range(j,9)) for j in range(9))
                for v0, sv in vs:
                    local["raw"] += 1
                    d, rem = divmod(size-sv, 9)
                    if rem or d < 0:
                        continue
                    local["size"] += 1
                    v = tuple(x+d for x in v0)
                    if any(not a <= x <= b for a,x,b in zip(lower,v,upper)):
                        local["C0"] += 1
                        continue
                    hs = hives(l,m,v,4)
                    local["C"+str(len(hs))] += 1
                    if len(hs) == 3:
                        f.write(json.dumps([l,m,v,hs],separators=(",",":"))+"\n")
                        if example is None:
                            example = (l,m,v)
            f.flush()
            stats.update(local)
            print(mb, vb, dict(local), "elapsed", round(monotonic()-start,1), flush=True)
print("TOTAL (C4 means >=4):", dict(stats), "first base-three triple:", example)
```

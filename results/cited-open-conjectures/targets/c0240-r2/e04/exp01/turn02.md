```python
import os, tempfile, time
from collections import Counter
import numpy as np

data = np.load("/tmp/translate29__d85omgc.npz")
assert len(data["pending"]) == 0
cases = [tuple(map(int, row)) for row in data["survivors"]]
n = 29
U = (1 << n) - 1
pc = np.array([x.bit_count() for x in range(32768)], dtype=np.uint8)

def rot(x, t):
    return ((x << t) & U) | (x >> (29-t))

def norm(x):
    return rot(x, (1-(x & -x).bit_length()) % 29)

def sub(x):
    while x:
        yield x
        x = (x-1) & x

def ands(values):
    a = np.full(1 << len(values), U, dtype=np.uint32)
    for i, v in enumerate(values):
        h = 1 << i
        a[h:2*h] = a[:h] & v
    return a

def small_weights(m, maxr):
    pts = [i for i in range(29) if m >> i & 1]
    vals = [sum(1 << ((i-j) % 29) for j in pts) for i in pts]
    a, b = ands(vals[:len(vals)//2]), ands(vals[len(vals)//2:])
    counts = Counter()
    stride = max(1, (1 << 20)//len(b))
    for j in range(0, len(a), stride):
        z = (a[j:j+stride, None] & b).ravel()
        z = z[pc[z & 32767] + pc[z >> 15] <= maxr]
        k, v = np.unique(z, return_counts=True)
        counts.update(dict(zip(k.tolist(), v.tolist())))
    assert all(w & 1 for w in counts)
    return counts

def anchor_bounds(m, ranks):
    c = m.bit_count()
    wins = [rot(m,t) for t in range(n)]
    rs = [r for r in range(3,29) if ranks >> r & 1]
    w = small_weights(m, max(rs))
    bysize = [[] for _ in range(max(rs)+1)]
    for q, v in w.items():
        bysize[q.bit_count()].append((q,v))
    counts = Counter()
    anchors = []
    summary = {}
    for r in range(1, max(rs)+1):
        if r in rs:
            full = Counter()
            def eligible(q):
                s = norm(q)
                if s not in full:
                    j = U
                    for i in range(s.bit_length()):
                        if s >> i & 1:
                            j &= wins[i]
                    full[s] = (1 << j.bit_count()) - counts[s]
                    assert full[s] >= 0
                return full[s]
            assert eligible(1) == (1 << c) - sum(v for k in range(1,r) for _,v in bysize[k])
            tested, mx, alive = 0, 0, 0
            for q,v in bysize[r]:
                if any(rot(q,i) < q for i in range(1,29)):
                    continue
                # Every orbit's least integer mask is odd (right shifting an
                # even mask decreases it), so it occurs in this one-star table.
                ub = sum((1 if s.bit_count() & 1 else -1)*eligible(s) for s in sub(q))
                assert v <= ub <= r*eligible(1)
                tested += 1
                mx = max(mx, ub)
                if ub > 1 << c:
                    anchors.append((c,m,r,q,ub))
                    alive += 1
            assert tested*r == len(bysize[r])
            summary[r] = tested, alive, mx
        if r < max(rs):
            for q,v in bysize[r]:
                # All exact masks containing bit zero are present, with their
                # genuine global multiplicities. Accumulate only subsets with bit zero.
                counts[1] += v
                for s in sub(q ^ 1):
                    counts[s|1] += v
    return anchors, summary

print("input classes and surviving minimum-rank profiles:",
      sorted(Counter((c,tuple(r for r in range(3,29) if b>>r&1)) for c,m,b in cases).items()),
      flush=True)
start = time.monotonic()
rows, done = [], []
for c0 in sorted(set(c for c,m,b in cases)):
    stats = Counter()
    mx = {}
    for c,m,b in cases:
        if c != c0:
            continue
        if time.monotonic()-start > 215:
            break
        a, summary = anchor_bounds(m,b)
        rows.extend(a)
        done.append(m)
        stats["classes"] += 1
        stats["classes left"] += bool(a)
        for r,(k,l,u) in summary.items():
            stats["anchors"] += k
            stats["anchors left"] += l
            mx[r] = max(mx.get(r,0),u)
    print(c0, dict(stats), "max eligible weights in anchor union by r", mx, flush=True)
    if time.monotonic()-start > 215:
        break
fd,path = tempfile.mkstemp(prefix="anchor29_",suffix=".npz")
os.close(fd)
np.savez(path, rows=np.array(rows,dtype=np.int64).reshape(-1,5), done=np.array(done,dtype=np.int64))
print("first residual anchors (c,C,r,R,weight):", rows[:10])
print("checkpoint:",path,"classes processed:",len(done),"elapsed:",round(time.monotonic()-start,1))
```

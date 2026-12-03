```python
from itertools import product
from functools import lru_cache
from collections import Counter

# R(j) for the universal rectangle (0,0),(1,0),(0,1),(1,1).
# Keep its two-torsion points: a positive certificate here is valid
# for the full sumset. A miss here is NOT a counterexample.
def local(q, cap, j):
    a,b,c,d = cap
    h, n = q//2, j*q
    mask = 0
    for X in range(0, min(b+d,n)+1, h):
        for Y in range(0, min(c+d,n)+1, h):
            lo = max(0, X-b, Y-c, X+Y-n)
            hi = min(d, X, Y, a+X+Y-n)
            if lo <= hi:
                mask |= 1 << ((X//h % 2) + 2*(Y//h % 2))
    return mask

def signatures(q, size):
    c = size//q
    ans = Counter()
    for a,b,e in product(range(q),repeat=3):
        d = size-a-b-e
        if 0 <= d < q:
            cap = (a,b,e,d)
            ans[tuple(local(q,cap,c-i) for i in range(c+1))] += 1
    return ans

def push(m,u,v):
    ans = 0
    for p,s in enumerate((0,u,v,u^v)):
        if m >> p & 1:
            ans |= 1 << s
    return ans

def minimal(states):
    keep = []
    for z in sorted(set(states),key=lambda z:sum(v.bit_count() for v in z)):
        if not any(all((v & x)==v for v,x in zip(w,z)) for w in keep):
            keep.append(z)
    return keep

@lru_cache(None)
def plus(a,b):
    ans = 0
    for i in range(a.bit_length()):
        if a >> i & 1:
            for j in range(b.bit_length()):
                if b >> j & 1:
                    ans |= 1 << (i^j)
    return ans

for q in (4,8,16,32):
    sizes = [3*q-2,3*q-1,2*q-1,2*q-1]
    sig = {n:signatures(q,n) for n in set(sizes)}
    print("q",q,"size, ordered caps, two-torsion signatures:",
          [(n,sum(sig[n].values()),sorted(sig[n])) for n in sorted(sig)])
    states = [(1,)]
    for n in sizes:
        image = minimal(tuple(push(m,u,v) for m in s[:2])
                        for s in sig[n] for u,v in product(range(4),repeat=2))
        states = minimal(tuple(plus(m,top) for m in z)+(plus(z[0],down),)
                         for z in states for top,down in image)
    hist = Counter(sum(bool(m&1) for m in z[1:]) for z in states)
    print("rank 5: minimal terminal states",len(states),
          "histogram by number of successful deficit profiles",sorted(hist.items()),
          "unresolved two-torsion states", [z for z in states if not any(m&1 for m in z[1:])][:10],
          flush=True)
```

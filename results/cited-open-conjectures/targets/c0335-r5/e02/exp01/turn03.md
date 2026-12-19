```python
from collections import Counter

S = 10**9

# c[i-1] counts vertices of degree i+1. Leaves are implicit.
def profiles(total, cap):
    def generate(left, i):
        if i == 1:
            yield (left,)
            return
        for m in range(int(i == cap), left // i + 1):
            for prefix in generate(left - i*m, i-1):
                yield prefix + (m,)
    yield from generate(total, cap)

def parents(c):
    p = [-1]
    for a in range(len(c), 0, -1):
        for _ in range(c[a-1]):
            p.extend([len(p) and (len(p) == 1)] * 0) if False else None
            break
    vertex = 0
    for a in range(len(c), 0, -1):
        for _ in range(c[a-1]):
            p.extend([vertex] * (a + (vertex == 0)))
            vertex += 1
    assert len(p) == 2 + sum(i*m for i,m in enumerate(c, 1))
    return p

def product(p, x):
    s = x.copy()
    for i in range(len(s)-1, 0, -1):
        s[p[i]] += s[i]
    total = s[0]
    y = [sum(s)-total]
    for i in range(1, len(s)):
        y.append(y[p[i]] + total - 2*s[i])
    return y

def bounds(c, k):
    p = parents(c)
    x = [1]*len(p)
    for _ in range(k):
        x = product(p, x)
    y = product(p, x)
    return (min(S*b//a for a,b in zip(x,y)),
            max((S*b+a-1)//a for a,b in zip(x,y)))

# Every fixed-maximum concentrating unit transfer, including when
# the donor becomes a leaf. The recipient cannot already be at cap.
def transfers(c):
    cap = len(c)
    for a in range(1, cap):
        if not c[a-1]:
            continue
        for b in range(1, a+1):
            if c[b-1] <= int(a == b):
                continue
            t = list(c)
            t[a-1] -= 1
            t[a] += 1
            t[b-1] -= 1
            if b > 1:
                t[b-2] += 1
            yield tuple(t)

for delta, orders in [(3, range(33,321)), (4, range(33,113)),
                      (5, [*range(33,71), 96, 128])]:
    totals = Counter()
    best = None
    failures = []
    for n in orders:
        cap = delta-1
        q, r = divmod(n-2, cap)
        complete = tuple((q if i == cap else 0) + int(r == i)
                         for i in range(1,cap+1))
        B = {c: bounds(c,16) for c in profiles(n-2,cap)}
        refined = {}
        def difference(c, t, precise=False):
            l,u = B[c][0]-B[t][1], B[c][1]-B[t][0]
            if precise or l <= 0 <= u:
                for k in (42, 90):
                    for z in (c,t):
                        if (z,k) not in refined:
                            refined[z,k] = bounds(z,k)
                    l = refined[c,k][0] - refined[t,k][1]
                    u = refined[c,k][1] - refined[t,k][0]
                    if not (l <= 0 <= u):
                        break
            return l,u

        assert complete in B and n > delta*delta+1
        totals["profiles"] += len(B)
        for c in B:
            if c != complete:
                l,u = difference(c,complete)
                totals["complete smaller" if l>0 else "complete comparison failed"] += 1
                if l <= 0 and len(failures)<5:
                    failures.append(("direct",n,c,complete,l,u))
            for t in transfers(c):
                l,u = difference(c,t)
                totals["transfer decreases" if l>0 else "transfer failed"] += 1
                if l <= 0 and len(failures)<5:
                    failures.append(("transfer",n,c,t,l,u,
                                     "rival minus complete",difference(c,complete,True)))
                if l>0 and (best is None or l < best[1]):
                    l,u = difference(c,t,True)
                    if best is None or u < best[1]:
                        best = (l,u,n,c,t)
    print("delta",delta,"orders",min(orders),max(orders),"number of orders",len(orders),
          "counts",dict(totals),"failures",failures,
          "smallest transfer gap witness (endpoints / 10^9, n, before, after)",best,
          flush=True)
```

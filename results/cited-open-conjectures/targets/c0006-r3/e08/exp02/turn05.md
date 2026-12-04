```python
from collections import Counter
import numpy as np

def periodic(q):
    r = (q - 1) // 2
    c = (1, r + 2) * r + (1,)
    d = (0, r + 1) * (r - 1) + (0,)
    return c, d

def graph(q, k, s, c, d):
    n = (k - 1) * q + s
    p, h = len(c), len(d)
    m = n - p - h
    assert m >= 0
    i, j = np.indices((n, n))
    B = (i < j) & (j - i < q)
    B[:p, :p] = np.triu(np.ones((p, p), dtype=bool), 1)
    B[n-h:, n-h:] = np.triu(np.ones((h, h), dtype=bool), 1)
    C = np.array(c)[:, None]
    D = np.array(d[::-1])[None, :]
    B[:p, p:n-h] = np.arange(p+1, n-h+1)[None, :] < q + C
    B[p:n-h, n-h:] = np.arange(p+1, n-h+1)[:, None] > n+1-q-D
    B[:p, n-h:] = C + D <= s + 1
    return B

def longest(B, witness=False):
    n = len(B)
    L = np.ones(n, dtype=np.int32)
    R = L.copy()
    best, start = 1, n-1
    if witness:
        ls, rs = [L], [R]
    for g in range(1, n):
        E = B.diagonal(g)
        L, R = (np.maximum(L[:-1], E * (1 + R[1:])),
                np.maximum(R[1:], E * (1 + L[:-1])))
        if L[-1] > best:
            best, start = int(L[-1]), n-1-g
        if witness:
            ls.append(L)
            rs.append(R)
    if not witness:
        return best
    i, j, left = start, n-1, True
    path = []
    while i < j:
        g = j - i
        if left:
            if ls[g][i] == ls[g-1][i]:
                j -= 1
                continue
            path.append(i)
            i += 1
        else:
            if rs[g][i] == rs[g-1][i+1]:
                i += 1
                continue
            path.append(j)
            j -= 1
        left = not left
    path.append(i)
    assert len(path) == best
    assert all(B[min(a,b), max(a,b)] for a,b in zip(path,path[1:]))
    return best, tuple(v+1 for v in path)

def red_closures(B, k):
    n = len(B)
    incoming = [np.flatnonzero(~B[:j, j]).tolist() for j in range(n)]
    masks = [sum(1 << i for i in col) for col in incoming]
    reach = [1 << i for i in range(n)]
    for _ in range(k-1):
        nxt = []
        for col in incoming:
            starts = 0
            for i in col:
                starts |= reach[i]
            nxt.append(starts)
        reach = nxt
    return sum((a & b).bit_count() for a,b in zip(masks,reach))

for delta in (0, 1):
    # delta=0: B(k,q+1)-1. delta=1: B(k,q+1) itself.
    for parity in (1, 0):
        hist, failed, simple = Counter(), [], []
        for q in range(3 if parity else 4, 65, 2):
            c,d = periodic(q)
            s = (q-1)//2 + delta
            for k in (3,4,5,6,7):
                G = graph(q,k,s,c,d)
                P = longest(G)
                closings = red_closures(G,k)
                hist[(k, P-q, bool(closings))] += 1
                if k in (3,7) and q <= 10:
                    simple.append((q,k,len(G),P,closings))
                if (P > q or closings) and len(failed)<2:
                    failed.append((q,k,s,closings,longest(G,True)))
                if delta and P <= q and not closings:
                    print("COUNTEREXAMPLE",dict(q=q,k=k,s=s,c=c,d=d,N=len(G),
                          longest_blue_AP=P,red_closings=0),flush=True)
                    raise SystemExit
        print("delta parity",delta,parity,"histogram(k,P-q,has_red_closure)",
              sorted(hist.items()),"small(q,k,N,P,red_closings)",simple,
              "first failing examples",failed,flush=True)
```

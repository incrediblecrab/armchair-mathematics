```python
from collections import Counter
from functools import cache
from math import gcd

P = 37
Q = (1, 2, 3, 4, 6, 9, 12, 18, 36)
K = [[0] * P for _ in range(P)]
for a in range(1, P):
    for b in range(1, P):
        K[a][b] = min(q * ((a+q-1)//q + (b+q-1)//q - 1) for q in Q)

def budgets(k, r, room=36):
    if not r:
        yield ()
    else:
        for d in range(k, room//r + 1):
            for tail in budgets(d, r-1, room-d):
                yield (d,) + tail

def caps(k, D, tight):
    E, r = 36-sum(D), len(D)
    return tuple(min(36-k-d, E+(r-2)*min(k,d-k+1),
                     gcd(k-1,36) if tight and d == k else 36) for d in D)

def populations(k, D, C):
    target, r = P-k, len(D)
    def visit(i, left, wmax, prefix):
        if i == r:
            if left == 0:
                yield prefix
            return
        lo = max(1, left-sum(C[i+1:]))
        if i and D[i] == D[i-1]:
            lo = max(lo, prefix[-1])
        hi = min(C[i], left-(r-i-1), 36+k-wmax-D[i])
        for n in range(lo, hi+1):
            yield from visit(i+1, left-n, max(wmax,n+D[i]), prefix+(n,))
    yield from visit(0,target,0,())

@cache
def profiles(n, f):
    # Conjugate partitions: U[s-1] = number of fibers of size >= s.
    if n == 0:
        return ((),)
    if f == 0:
        return ()
    return tuple((a,)+t for a in range((n+f-1)//f,n+1)
                 for t in profiles(n-a,f-1) if not t or t[0] <= a)

@cache
def pair_raw(U,V):
    out = [0]*(len(U)+len(V)-1)
    for i,a in enumerate(U):
        for j,b in enumerate(V):
            out[i+j] = max(out[i+j], K[a][b])
    return tuple(out)

def witness(k, D, C, layered, source):
    r, E = len(D), 36-sum(D)
    for N in populations(k,D,C):
        opts = []
        for n,d in zip(N,D):
            opts.append([u for u in profiles(n,min(k,d-k+1))
                         if not source or sum(max(0,a-(r-2)) for a in u) <= E])
        if not all(opts):
            continue
        order = sorted(range(r),key=lambda i:len(opts[i]))
        def dfs(chosen, layers):
            if len(chosen) == r:
                return tuple(dict(chosen)[i] for i in range(r)), layers
            i = order[len(chosen)]
            for u in opts[i]:
                new = list(layers)
                good = True
                for j,v in chosen:
                    for m,raw in enumerate(pair_raw(u,v)):
                        h = m+1
                        if layered:
                            internal = sum(d >= h for l,d in enumerate(D)
                                           if l != i and l != j)
                            new[m] = max(new[m],raw-internal)
                        elif h*max(0,raw-r+2) > E:
                            good = False
                            break
                    if not good:
                        break
                if not good:
                    continue
                if layered:
                    for m in range(len(new)-2,-1,-1):
                        new[m] = max(new[m],new[m+1])
                    if sum(new) > E:
                        continue
                ans = dfs(chosen+[(i,u)],tuple(new))
                if ans is not None:
                    return ans
        ans = dfs([], (0,)*(2*k-1))
        if ans is not None:
            return N, ans
    return None

k = 6
for tight in (False,True):
    counts = Counter()
    retained = []
    for r in range(4,36//k+1):
        for D in budgets(k,r):
            C = caps(k,D,tight)
            if sum(C) < P-k or next(populations(k,D,C),None) is None:
                continue
            counts[r,'arithmetic'] += 1
            old = witness(k,D,C,False,False)
            if old is None:
                continue
            counts[r,'old'] += 1
            new = witness(k,D,C,True,False)
            if new is None:
                continue
            counts[r,'layers'] += 1
            extra = witness(k,D,C,True,True)
            if extra is not None:
                counts[r,'layers+source'] += 1
            if tight:
                retained.append((D,36-sum(D),new))
    print("k=6; exact d=k capacity enabled:",tight)
    for r in range(4,7):
        print("r",r,"arithmetic, old, layers, layers+source:",
              [counts[r,s] for s in ('arithmetic','old','layers','layers+source')])
    for D,E,(N,(U,L)) in retained:
        print("D",D,"Ecap",E,"N",N,"U",U,"layer lower bounds",tuple(x for x in L if x))
```

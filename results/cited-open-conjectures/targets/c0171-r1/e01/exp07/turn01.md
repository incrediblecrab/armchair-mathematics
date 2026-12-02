```python
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import isqrt, lcm
from random import Random
import networkx as nx
import sympy as sp

S = lcm(*range(1, 65)) * 10**24
rng = Random(643)

@lru_cache(None)
def weight(p):
    q = isqrt(S*S // p)
    return q, q + (q*q*p != S*S)

def radical(h):
    return sum(c / sp.sqrt(p) for p, c in h.items() if c)

def routes(kind, params):
    out = []
    for i, (a, b, k) in enumerate(params):
        u, v = (i+1) % 3, (i+2) % 3
        if kind == "bundles":
            if a == b:
                out.append((u, v, a, 1+k))
            else:
                out.append((u, v, a, 1))
                if k:
                    out.append((u, v, b, k))
        else:
            # a is the cycle gap OPPOSITE mark i; b is its primary arm length.
            out.append((u, v, a, 1))
            if b == 2:
                out.append((i, -1, 2, 1+k))
            else:
                out.append((i, -1, b, 1))
                if k:
                    out.append((i, -1, 2, k))
    return out

def evaluate(Q):
    deg = [0]*3
    D = [[0 if i == j else 10**30 for j in range(3)] for i in range(3)]
    for u,v,L,k in Q:
        deg[u] += k
        if v >= 0:
            deg[v] += k
            D[u][v] = D[v][u] = min(D[u][v], L)
    for t,i,j in product(range(3), repeat=3):
        D[i][j] = min(D[i][j], D[i][t]+D[t][j])

    h = Counter()  # product of the two line-vertex degrees -> edge count
    inc = [Counter() for _ in range(3)]
    for u,v,L,k in Q:
        a, b = deg[u], deg[v] if v >= 0 else 1
        x,y = (a+b-2,)*2 if L == 1 else (a,b)
        inc[u][x] += k
        if v >= 0:
            inc[v][y] += k
        if L == 2:
            h[x*y] += k
        elif L >= 3:
            h[2*x] += k
            h[2*y] += k
            h[4] += (L-3)*k
    for bag in inc:
        items = list(bag.items())
        for j,(d,c) in enumerate(items):
            h[d*d] += c*(c-1)//2
            for e,f in items[:j]:
                h[d*e] += c*f
    h = +h

    rad = sum(L for _,_,L,_ in Q)+1
    center = None
    for s,(u,v,L,k) in enumerate(Q):
        for i in range(L):
            j = L-1-i
            # A[t] = distance from center midpoint to joint t, plus 1/2.
            A = [i+1+x for x in D[u]]
            if v >= 0:
                A = [min(x, j+1+y) for x,y in zip(A,D[v])]
            ecc = 0
            for t,(a,b,M,c) in enumerate(Q):
                m = M-1
                if t == s and c == 1:
                    if b < 0:
                        e = max(i,j)
                    else:
                        e = max(min(i,(i+A[a])//2), min(j,(j+A[b])//2))
                elif b < 0:
                    e = A[a]+m
                else:
                    # max over integer x in [0,m] of min(A[a]+x,A[b]+m-x).
                    e = min(A[a]+m, A[b]+m, (A[a]+A[b]+m)//2)
                # If c>1 on the center route, another copy dominates its own.
                ecc = max(ecc,e)
                if ecc >= rad:
                    break
            if ecc < rad:
                rad, center = ecc,(s,i)
    return h,rad,center

def direct(Q):
    H = nx.Graph()
    fresh = 3
    for u,v,L,k in Q:
        for _ in range(k):
            path = [u] + list(range(fresh,fresh+L-1))
            fresh += L-1
            if v < 0:
                path.append(fresh)
                fresh += 1
            else:
                path.append(v)
            nx.add_path(H,path)
    G = nx.line_graph(H)
    return Counter(G.degree(x)*G.degree(y) for x,y in G.edges()),nx.radius(G)

def scan(kind, label, params_iter):
    count = negative = zero = 0
    best = None
    global_lo = None
    by_k = {}
    for params in params_iter:
        Q = routes(kind,params)
        h,r,center = evaluate(Q)
        if count in (0,1,7,23,85) and sum(L*k for _,_,L,k in Q) < 120:
            assert direct(Q) == (h,r), (kind,params)
        lo = hi = -r*S
        for p,c in h.items():
            a,b = weight(p)
            lo += c*a
            hi += c*b
        if lo <= 0 <= hi:
            if lo == hi:
                sign = 0
            else:
                sign = int(sp.sign(radical(h)-r))
        else:
            sign = 1 if lo > 0 else -1
        negative += sign < 0
        zero += sign == 0
        count += 1
        kval = sum(t[2] for t in params)
        by_k[kval] = lo if kval not in by_k else min(lo,by_k[kval])
        global_lo = lo if global_lo is None else min(global_lo,lo)
        if best is None or hi < best[0]:
            best = hi,params,r,h,center
        if sign < 0:
            print("COUNTEREXAMPLE",kind,params,"rad",r,"R",radical(h),"hist",sorted(h.items()),flush=True)
            break
    hi,params,r,h,center = best
    print(kind,label,"count",count,"negative",negative,"zero",zero)
    print("minimum slack enclosure / 10^12:",
          global_lo*10**12//S, -((-hi*10**12)//S))
    print("upper witness",params,"rad",r,"R",radical(h),"hist",sorted(h.items()),
          "center (route index, zero-based position)",center)
    if label == "grid":
        print("certified slack lower bounds by total extra multiplicity, in millionths:",
              [(k,v*10**6//S) for k,v in sorted(by_k.items())])
    print(flush=True)

for kind in ("bundles","arms"):
    options = []
    seen = set()
    for a,b,k in product(range(1,6), range(2 if kind=="bundles" else 1,6), range(1,4)):
        sig = tuple(sorted([a]+[b]*k)) if kind=="bundles" else (a,b,k)
        if sig not in seen:
            seen.add(sig)
            options.append((a,b,k))
    scan(kind,"grid",combinations_with_replacement(options,3))
    lengths = [1,2,3,4,5,7,12,17,32,63,128]
    def mixed():
        for _ in range(1200):
            yield tuple((rng.choice(lengths),
                         rng.choice(lengths[1:] if kind=="bundles" else lengths),
                         rng.choice([1,1,2,3,7,16,63,256])) for i in range(3))
    scan(kind,"mixed",mixed())
```

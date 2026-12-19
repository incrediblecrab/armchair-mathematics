```python
from collections import Counter
import networkx as nx

# Solver-free audit: test whether even the endpoint zero budgets allow
# the witnesses to coexist. No mixed blocks, intervals, or twins are fixed.
def bits(v):
    while v:
        b = v & -v
        yield b.bit_length() - 1
        v ^= b

def branch(G, v, parent):
    return tuple(sorted(branch(G, w, v) for w in G[v] if w != parent))

parts = [(1, 0, (0,)), (0, 1, ())]
for n in range(2, 14):
    for G in nx.nonisomorphic_trees(n):
        co = nx.bipartite.color(G)
        c = nx.center(G)
        swaps = len(c) == 2 and branch(G, *c) == branch(G, *reversed(c))
        for a in range(1 if swaps else 2):
            R = [v for v in G if co[v] == a]
            C = [v for v in G if co[v] != a]
            parts.append((len(R), len(C), tuple(
                sum(1 << j for j, w in enumerate(C) if w in G[v]) for v in R)))
parts.sort(key=lambda t: (t[0] + t[1], t))

def forests(a, b, k, first=0, F=(), offset=0, largest=0):
    if not k:
        if not (a or b):
            yield F, largest
        return
    for z in range(first, len(parts)):
        x, y, T = parts[z]
        if (x+y)*k > a+b:
            break
        if x <= a and y <= b:
            yield from forests(a-x, b-y, k-1, z, F+tuple(v << offset for v in T),
                               offset+y, x+y)

def transpose(F, s):
    return tuple(sum(1 << i for i,v in enumerate(F) if v >> j & 1) for j in range(s))

def shores(F, s):
    n = len(F)
    deg = [v.bit_count() for v in F]
    U = [0]*(1 << n)
    D = U.copy()
    maxdef = [-100]*(1 << n)
    positive = sum(1 << i for i,v in enumerate(F) if v)
    for I in range(1,1 << n):
        b = I & -I
        K = I ^ b
        v = F[b.bit_length()-1]
        U[I] = N = U[K] | v
        D[I] = D[K] | (U[K] & v)
        t = I.bit_count()
        f = t-N.bit_count()
        maxdef[I] = max(f, max(maxdef[I^(1 << i)] for i in bits(I)))
        if t < 3 or f < 0 and N.bit_count() > 3 or maxdef[I] != f:
            continue
        low = 3+f
        q = n-low
        if low < t or q < 0:
            continue
        if q and n-t < (4 if q > 3 else 3):
            continue
        needs = [max(0,5-deg[i]) for i in bits(I)]
        if max(needs) > low or 4*q-min(3,q)+sum(needs) > 4*n-3:
            continue
        # At t=3 the two noncrossing high copies see exactly the same
        # five neighbors. Neither can have a heavy edge: its twin could
        # be added to that edge's tight shore without growing N.
        if t == 3 and (I & positive).bit_count() != 1:
            continue
        for i in bits(I):
            for j in bits(F[i] & ~D[I]):
                J = (((1 << s)-1) ^ N) | (1 << j)
                yield (i,j), (I,J,0,q)

def audit(F,T,h):
    r,s = len(F),len(T)
    edges = [(i,j) for i,v in enumerate(F) for j in bits(v)]
    opts = {e:set() for e in edges}
    for e,o in shores(F,s):
        opts[e].add(o)
    for (j,i),(J,I,b,a) in shores(T,r):
        opts[i,j].add((I,J,a,b))
    if not all(opts.values()):
        return "missing individual witness", None
    target = 11*h-2*(r*s-h)
    while True:
        mx = {e:max(a+b for I,J,a,b in opts[e]) for e in edges}
        total = sum(mx.values())
        if total < target:
            return "high-high zero budget", (target,total)
        lo = {e:min(J.bit_count()+b-1 for I,J,a,b in opts[e]) for e in edges}
        hi = {e:min(I.bit_count()+a-1 for I,J,a,b in opts[e]) for e in edges}
        rc = [sum(lo[e] for e in edges if e[0]==i) for i in range(r)]
        cc = [sum(hi[e] for e in edges if e[1]==j) for j in range(s)]
        if max(rc+cc)>10:
            return "single endpoint zero budget", max(rc+cc)
        if sum(rc)>11*r+3-h or sum(cc)>11*s+3-h:
            return "total one-shore zero budget", None
        new = {}
        for e in edges:
            i,j = e
            kept = set()
            for I,J,a,b in opts[e]:
                if (total-mx[e]+a+b < target or rc[i]-lo[e]+J.bit_count()+b-1>10
                    or cc[j]-hi[e]+I.bit_count()+a-1>10):
                    continue
                if any(not any(not (P & J) for M,P,c,d in opts[f])
                       for f in edges if f!=e and f[0]==i):
                    continue
                if any(not any(not (M & I) for M,P,c,d in opts[f])
                       for f in edges if f!=e and f[1]==j):
                    continue
                kept.add((I,J,a,b))
            if not kept:
                return "no compatible option", None
            new[e] = kept
        if new == opts:
            return "survives audit", tuple(F)
        opts = new

for r,s,h,expected in [(7,8,11,2760),(7,8,12,4385),(6,9,12,2962)]:
    hist,plant,deficits = Counter(),Counter(),Counter()
    for F,size in forests(r,s,15-h):
        T = transpose(F,s)
        if size > 11:
            # 11 zero incidences per tree edge, at most 10 per vertex.
            assert 11*(size-1)>10*size
            reason,detail = "component zero budget", None
        else:
            reason,detail = audit(F,T,h)
        hist[reason] += 1
        if T.count(0)>=2 and any(v.bit_count()==1 for v in T):
            plant[reason] += 1
        if detail is not None:
            deficits[reason,detail] += 1
    assert sum(hist.values()) == expected
    print((r,s,h), "all forests:", dict(sorted(hist.items())),
          "numerical obstructions:", sorted(deficits.items()),
          "twin-plant-compatible forest counts:", dict(sorted(plant.items())), flush=True)
```

```python
import itertools as it
import json
import shutil
import subprocess
import tempfile
from collections import Counter
from functools import lru_cache
from pathlib import Path

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def edges(g):
    return [(u, v) for u, row in enumerate(g) for v in bits(row) if u < v]

def adj(n, es):
    a = [0] * n
    for u, v in es:
        assert u != v and not (a[u] >> v & 1)
        a[u] |= 1 << v
        a[v] |= 1 << u
    return tuple(a)

def port(g):
    p, = [v for v, row in enumerate(g) if row.bit_count() == 2]
    return p

def canon(g):
    n = len(g)
    initial = tuple(sum(1 << v for v in range(n) if g[v].bit_count() == d)
                    for d in sorted({row.bit_count() for row in g}))
    def visit(P):
        while True:
            Q = []
            for cell in P:
                if not cell & (cell - 1):
                    Q.append(cell)
                    continue
                groups = {}
                for v in bits(cell):
                    k = tuple((g[v] & c).bit_count() for c in P)
                    groups[k] = groups.get(k, 0) | (1 << v)
                Q.extend(groups[k] for k in sorted(groups))
            if len(Q) == len(P):
                break
            P = tuple(Q)
        if len(P) == n:
            order = [c.bit_length() - 1 for c in P]
            label = {v: 1 << i for i, v in enumerate(order)}
            return tuple(sum(label[w] for w in bits(g[v])) for v in order)
        i = min((i for i, c in enumerate(P) if c & (c - 1)),
                key=lambda i: P[i].bit_count())
        c = P[i]
        return min(visit(P[:i] + (1 << v, c ^ (1 << v)) + P[i+1:])
                   for v in bits(c))
    return visit(initial)

arms, cubes = {}, {}
geng = shutil.which("geng") or shutil.which("nauty-geng")
if geng:
    import networkx as nx
    for n in range(4, 14):
        m = 3*n//2
        data = subprocess.check_output(
            [geng, "-cq", "-d2" if n % 2 else "-d3", "-D3", str(n), f"{m}:{m}"])
        (arms if n % 2 else cubes)[n] = [
            adj(n, nx.from_graph6_bytes(line).edges()) for line in data.splitlines()]
else:
    cubes[4] = [adj(4, it.combinations(range(4), 2))]
    for n in range(5, 14, 2):
        found = set()
        for g in cubes[n-1]:
            es = edges(g)
            for e in es:
                a, b = e
                found.add(canon(adj(n, [f for f in es if f != e] +
                                    [(a,n-1), (b,n-1)])))
        for g in arms.get(n-2, []):
            p = port(g)
            a, b = bits(g[p])
            u, v = n-2, n-1
            es = [f for f in edges(g) if p not in f]
            found.add(canon(adj(n, es + [(p,u),(p,v),(u,v),(u,a),(v,b)])))
        for g in arms.get(n-4, []):
            x = port(g)
            r, u, v, t = range(n-4, n)
            found.add(canon(adj(n, edges(g) +
                                [(x,t),(t,u),(t,v),(u,v),(u,r),(v,r)])))
        arms[n] = sorted(found)
        if n < 13:
            found = set()
            for g in arms[n]:
                p = port(g)
                es = edges(g)
                for e in es:
                    if p not in e:
                        a, b = e
                        found.add(canon(adj(n+1, [f for f in es if f != e] +
                                            [(a,n),(b,n),(p,n)])))
            cubes[n+1] = sorted(found)

assert [len(cubes[n]) for n in (4,6,8,10,12)] == [1,2,5,19,85]

@lru_cache(None)
def planes(n):
    full = (1 << (1 << n)) - 1
    return full, tuple((full // ((1 << (1 << v)) + 1)) << (1 << v)
                       for v in range(n))

def profile(g):
    n, p = len(g), port(g)
    full, M = planes(n)
    ok = full
    for v, row in enumerate(g):
        for a, b in it.combinations(bits(row), 2):
            ok &= (M[v] | M[a] | M[b]) & ~(M[v] & M[a] & M[b])
    a, b = bits(g[p])
    def weights(x):
        return tuple(sorted({2*m.bit_count()-n for m in bits(x)}))
    return weights(ok & ~M[p]), weights(ok & M[p] & ~(M[a] | M[b]))

reps = {}
for n in sorted(arms):
    counts = Counter()
    for g in arms[n]:
        P = profile(g)
        counts[P] += 1
        reps.setdefault(P, g)
    print("order, nonisomorphic arms, distinct profiles, seeds missing -1 in O:",
          n, len(arms[n]), len(counts), sum(c for (o,s),c in counts.items() if -1 not in o))

def dominates(P, Q):
    return all(set(a) <= set(b) for a,b in zip(P,Q))

front = {P:g for P,g in reps.items()
         if not any(R != P and len(h) <= len(g) and dominates(R,P)
                    for R,h in reps.items())}
print("seed profiles total:", len(reps), "size-aware frontier:", len(front))
for P,g in sorted(front.items(), key=lambda item: (len(item[1]), item[0])):
    print("n,O,S,edges:",len(g), *P, edges(g))

work = Path(tempfile.mkdtemp(prefix="quasi-arm-"))
(work/"seeds.json").write_text(json.dumps({
    "cubes": cubes,
    "profiles": [[o,s,g] for (o,s),g in reps.items()],
    "counts": {n:len(gs) for n,gs in arms.items()}
}))
print("data for block convolution:", str(work/"seeds.json"))
```

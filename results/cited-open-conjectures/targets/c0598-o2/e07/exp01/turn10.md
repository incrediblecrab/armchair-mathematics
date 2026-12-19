```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
import networkx as nx

cores = r"""
M?CaC?NKqiTPrC{G?
M?C_X`BTBOOZdIiK?
M@Q?xXUXSstKsYwd?
M?KqIPRWsirQhXii?
M@Q?wxdXdQtSsTsi?
M??HiidpbpvIugyo?
M???WgWXLQyRww~??
MBj@IQOHYTqZFwww?
M?CaYiLdbPuXyS{g?
M??GhLXYbgRJiilK?
MK??GTThQstSNOr__
M?TclOTIaFpe{B{K?
MK??GPRVDEtcNoro?
M?CaYhg[CZquiskw?
M@Q?xXSXCrtUssww?
""".split()

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def paths(a, k):
    def grow(p, forbidden):
        if len(p) == k:
            if p[0] < p[-1]:
                yield p
            return
        i = p[-1]
        for j in bits(a[i] & ~forbidden):
            yield from grow(p + (j,), forbidden | a[i] | (1 << j))
    for i in range(len(a)):
        yield from grow((i,), 1 << i)

def build(a, masks, edges=()):
    h = len(a)
    q = a + [0]*(1+len(masks))
    for i, x in enumerate(masks, h+1):
        q[i] = x | (1 << h)
        for j in bits(q[i]):
            q[j] |= 1 << i
    for i, j in edges:
        i += h+1
        j += h+1
        q[i] |= 1 << j
        q[j] |= 1 << i
    return q

def fp(q, h):
    n = len(q)
    N = [v | (1 << i) for i, v in enumerate(q)]
    ps = list(combinations_with_replacement(range(n), 2))
    ix = {p:i for i,p in enumerate(ps)}
    moves = [{ix[min(x,y),max(x,y)] for x in bits(N[i]) for y in bits(N[j])} for i,j in ps]
    s = [((1 << h)-1) & ~(N[i] | N[j]) for i,j in ps]
    while True:
        reply = []
        for m in s:
            v = m
            for i in bits(m):
                v |= q[i]
            reply.append(v)
        t = []
        for m, ds in zip(s, moves):
            for d in ds:
                m &= reply[d]
                if not m:
                    break
            t.append(m)
        if t == s:
            return sum(m.bit_count() for m in s), sum(map(bool,s)), len(ps)
        s = t

for key in cores:
    g = nx.from_graph6_bytes(key.encode())
    h = len(g)
    a = [sum(1 << j for j in g[i]) for i in range(h)]
    p4 = [(sum(1 << i for i in p), (1 << p[0]) | (1 << p[-1])) for p in paths(a,4)]
    ms = []
    for x in range(1,1 << h):
        if x.bit_count() > 6 or any((y := x & p) & e and y.bit_count() == 1 for p,e in p4):
            continue
        q = build(a,[x])
        if next(paths(q,6), None) is None:
            states,live,total = fp(q,h)
            if live == total:
                ms.append(x)
    if not ms:
        continue
    caps = [7 - m.bit_count() for m in a]
    weight, t = min((sum(caps[i] for i in bits(t)), t) for t in range(1,1 << h)
                    if all(t & x for x in ms))
    print("core",key,"resistant single masks",ms,
          "capacity transversal",[(i,caps[i]) for i in bits(t)],"total",weight,flush=True)
    prev = {(x,) for x in ms}
    for size in range(2,8):
        out = Counter()
        nxt = set()
        example = None
        for seq in combinations_with_replacement(ms,size):
            if not all(seq[:i]+seq[i+1:] in prev for i in range(size)):
                continue
            q0 = build(a,seq)
            if max(map(int.bit_count,q0))>7:
                continue
            out["degree-legal tuples"] += 1
            es = list(combinations(range(size),2))
            for em in range(1 << len(es)):
                edges = [es[i] for i in bits(em)]
                q = build(a,seq,edges)
                if max(map(int.bit_count,q))>7:
                    continue
                out["degree-legal completions"] += 1
                if next(paths(q,6),None) is not None:
                    continue
                out["P6-free completions"] += 1
                z = fp(q,h)
                if z[1] == z[2]:
                    out["stationary-resistant completions"] += 1
                    nxt.add(seq)
                    example = (seq,edges,z)
        print("size",size,dict(out),"viable mask tuples",len(nxt),"example",example,flush=True)
        prev = nxt
        if not prev:
            break
```

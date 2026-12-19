```python
import shutil, importlib.util, itertools
from collections import Counter
import networkx as nx

print("executables", {s: shutil.which(s) for s in
      ("g++", "clang++", "cc", "geng", "nauty-geng", "labelg", "nauty-labelg", "shortg")})
print("modules", {s: importlib.util.find_spec(s) is not None
                  for s in ("pynauty", "igraph", "numba", "pysat")})

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def paths(A, length):
    def grow(p, forbidden):
        if len(p) == length:
            if p[0] < p[-1]:
                yield p
            return
        i = p[-1]
        for j in bits(A[i] & ~forbidden):
            yield from grow(p+(j,), forbidden | A[i] | (1 << j))
    for i in range(len(A)):
        yield from grow((i,), 1 << i)

def build(A, xs):
    n = len(A)
    B = list(A) + [0]*(1+len(xs))
    for j,x in enumerate(xs, n+1):
        B[j] = x | (1 << n)
        B[n] |= 1 << j
        for i in bits(x):
            B[i] |= 1 << j
    return B

def game(A, h):
    # Safe robber vertices at the beginning of a cop turn, indexed by cop multiset.
    n = len(A)
    N = [m | (1 << i) for i,m in enumerate(A)]
    pairs = list(itertools.combinations_with_replacement(range(n), 2))
    idx = {p:i for i,p in enumerate(pairs)}
    moves = [set(idx[min(x,y),max(x,y)] for x in bits(N[a]) for y in bits(N[b]))
             for a,b in pairs]
    full = (1 << h)-1
    S = [full & ~(N[a] | N[b]) for a,b in pairs]
    cache = {0:0}
    def replies(m):
        if m not in cache:
            b = m & -m
            cache[m] = (N[b.bit_length()-1] & full) | replies(m ^ b)
        return cache[m]
    while True:
        cover = [replies(m) for m in S]
        T = []
        for m,ds in zip(S,moves):
            for d in ds:
                m &= cover[d]
                if not m:
                    break
            T.append(m)
        if S == T:
            return sum(m.bit_count() for m in S), sum(map(bool,S)), len(S)
        S = T

G = nx.from_graph6_bytes(b"M?CaC?NKqiTPrC{G?")
A = [sum(1 << j for j in G[i]) for i in range(len(G))]
h = len(A)
print("supplied core", "degree", max(map(int.bit_count,A)),
      "induced P6", sum(1 for _ in paths(A,6)), "unrestricted 2-cop fixed point", game(A,h))
p4 = [(sum(1 << i for i in p), (1 << p[0]) | (1 << p[-1])) for p in paths(A,4)]
for D in (6,7):
    allowed = sum(1 << i for i,m in enumerate(A) if m.bit_count() < D)
    counts = Counter()
    survivors = []
    x = allowed
    while x:
        if x.bit_count() < D:
            counts["degree-legal"] += 1
            if all(not ((z := x & p) and z & (z-1) == 0 and z & ends) for p,ends in p4):
                counts["endpoint-legal"] += 1
                B = build(A,[x])
                if next(paths(B,6), None) is None:
                    counts["P6-free single"] += 1
                    states,live,total = game(B,h)
                    if live == total:
                        counts["resistant single"] += 1
                        survivors.append(x)
        x = (x-1) & allowed
    pair_counts = Counter()
    pair_survivors = []
    for x,y in itertools.combinations_with_replacement(survivors,2):
        if any(m.bit_count()+((x>>i)&1)+((y>>i)&1)>D for i,m in enumerate(A)):
            continue
        pair_counts["degree-legal"] += 1
        states,live,total = game(build(A,[x,y]),h)
        if live == total:
            pair_counts["resistant with xy omitted"] += 1
            pair_survivors.append((x,y))
    print("ambient degree",D,dict(counts),dict(pair_counts),
          "first resistant pairs",pair_survivors[:5], flush=True)
```

```python
from collections import Counter
from functools import lru_cache

# Same q=9, r=k=5 transfer, now with two independently chosen cap tuples
# on complementary contiguous blocks. Put the incoming twist at ANY site.
q, sites, L, target = 9, 5, 17, 45
states = range(q)
stride = 4*L + 1
families = [(1,t) for t in states] + [(-2,2)]
caps = [(a,b,c,L-a-b-c) for a in range(L+1)
        for b in range(L-a+1) for c in range(L-a-b+1)]
tests, words = [], set()
for g,t in families:
    for m in (1,2):
        for pos in range(sites):
            w = tuple(t if i == pos else g for i in range(sites))
            x,y = w[:m],w[m:]
            tests.append((g,t,m,pos,x,y))
            words.update((x,y))
prefixes = sorted({w[:j] for w in words for j in range(1,len(w)+1)},
                  key=lambda p:(len(p),p))
sigs = {w:Counter() for w in words}
representative = {w:{} for w in words}

@lru_cache(None)
def H(a,b):
    h = [set() for _ in states]
    for x in range(a+1):
        for y in range(b+1):
            h[(x-y)%q].add(x+y)
    return h

@lru_cache(32768)
def reverse_bits(x,width):
    return int(format(x,"0%db"%width)[::-1],2)

def signature(P,n):
    # Small block goes u -> v; large block goes v -> u. Their shared
    # bit position denotes L*m minus the number selected in the small block.
    m = min(n,sites-n)
    width = L*m+1
    mask = (1 << width)-1
    out = 0
    for u in states:
        for v in states:
            if n == m:
                part = reverse_bits((P[v] >> (stride*u)) & mask,width)
            else:
                part = (P[u] >> (stride*v + target-L*m)) & mask
            out = (out << width) | part
    return out

diagnostic = {}
for cap in caps:
    a,b,c,d = cap
    h,j = H(a,b),H(c,d)
    ls = [[tuple({x+y for x in h[s] for y in j[v]}) for v in states]
          for s in states]
    steps = {g:[[(v,ls[(-v-g*u)%q][v]) for v in states
                 if ls[(-v-g*u)%q][v]] for u in states]
             for g in {w[-1] for w in prefixes}}
    paths = {():[1 << (stride*u) for u in states]}
    for w in prefixes:
        prev = paths[w[:-1]]
        P = [0]*q
        for u,edges in enumerate(steps[w[-1]]):
            z = prev[u]
            if z:
                for v,lengths in edges:
                    for ell in lengths:
                        P[v] |= z << ell
        paths[w] = P
        if w in sigs:
            s = signature(P,len(w))
            sigs[w][s] += 1
            representative[w].setdefault(s,cap)
            if (cap,w) in [((0,1,8,8),(0,)),((17,0,0,0),(1,1,1,1))]:
                diagnostic[cap] = s

@lru_cache(None)
def compare(x,y):
    # Nonnegative binomial weights: the exact indexed coefficient is zero
    # iff the two signatures have no common bit.
    zeros = 0
    first = None
    ys = tuple(sigs[y].items())
    for sx,nx in sigs[x].items():
        for sy,ny in ys:
            if not (sx & sy):
                zeros += nx*ny
                if first is None:
                    first = representative[x][sx],representative[y][sy]
    return zeros,first

for f in families:
    z = tested = 0
    ex = None
    for g,t,m,pos,x,y in tests:
        if (g,t) == f:
            k,e = compare(x,y)
            z += k
            tested += len(caps)**2
            if k and ex is None:
                ex = (m,pos,e)
    print("ordinary,twist", f, "two-block settings",tested,
          "zero exact N45",z,"first (small block size, twist site 0-based, caps)",ex,
          flush=True)

match = diagnostic[(0,1,8,8)] & diagnostic[(17,0,0,0)]
print("diagnostic: special caps (0,1,8,8) after twist 0, four ordinary",
      "(17,0,0,0) sites; feasible selected lengths in special site:",
      sorted({L-(i%(L+1)) for i in range(match.bit_length()) if match & (1<<i)}))
```

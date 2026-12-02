```python
from collections import Counter
from functools import cache, lru_cache
from math import comb
import sympy as sp

# Rebuild only the rank-11 theta coefficient rows needed for the pooled test.
# Every induced subgraph and simple quotient has at most two vertices of degree >2.
reps, ids = [], {}

@lru_cache(maxsize=100000)
def intern(g):
    n = len(g)
    hubs = [i for i in range(n) if g[i].bit_count() > 2]
    h = len(hubs)
    assert h <= 2
    A, B = (list(g[i] for i in hubs) + [0, 0])[:2]
    link = int(h == 2 and bool(A & (1 << hubs[1])))
    remaining = ((1 << n)-1) ^ sum(1 << i for i in hubs)
    ends = sum(1 << i for i in range(n) if g[i].bit_count() < 2)
    parts, swapped = [], []
    while remaining:
        todo = remaining & -remaining
        comp = todo
        while todo:
            bit = todo & -todo
            new = g[bit.bit_length()-1] & remaining & ~comp
            todo = (todo ^ bit) | new
            comp |= new
        remaining ^= comp
        a, b = (A & comp).bit_count(), (B & comp).bit_count()
        cycle = int(not (a or b or comp & ends))
        tag = 2*comp.bit_count() + cycle
        parts.append(9*tag + 3*a + b)
        swapped.append(9*tag + 3*b + a)
    code = tuple(sorted(parts))
    if h == 2:
        code = min(code, tuple(sorted(swapped)))
    sig = (h, link, code)
    if sig not in ids:
        ids[sig] = len(reps)
        reps.append(g)
    return ids[sig]

@cache
def induced(D):
    # Multiplicity of each induced graph type. Each proper retained set S
    # is counted n-|S| times by the single-vertex deletion deck.
    g = reps[D]
    n = len(g)
    deck = Counter()
    for i in range(n):
        low = (1 << i)-1
        deck[intern(tuple((v & low) | ((v >> (i+1)) << i)
                          for j,v in enumerate(g) if j != i))] += 1
    out = Counter()
    for J, w in deck.items():
        for K, c in induced(J).items():
            out[K] += w*c
    for K in out:
        out[K], rem = divmod(out[K], n-len(reps[K]))
        assert not rem
    out[D] = 1
    return out

@cache
def partitions(D):
    # Partition all vertices into connected blocks, recording the simple quotient.
    g = reps[D]
    n = len(g)
    N = 1 << n
    nb = [0]*N
    connected = bytearray(N)
    for s in range(1, N):
        bit = s & -s
        nb[s] = nb[s ^ bit] | g[bit.bit_length()-1]
        reach = bit
        while True:
            new = reach | (nb[reach] & s)
            if new == reach:
                break
            reach = new
        connected[s] = reach == s

    @cache
    def first_blocks(s):
        bit = s & -s
        rest = s ^ bit
        z = rest
        bs = []
        while True:
            if connected[z | bit]:
                bs.append(z | bit)
            if not z:
                return bs
            z = (z-1) & rest

    out = Counter()
    blocks, edges = [], []
    def visit(s):
        if not s:
            out[intern(tuple(edges))] += 1
            return
        k = len(blocks)
        for b in first_blocks(s):
            v = sum(1 << i for i, u in enumerate(blocks) if nb[b] & u)
            adj = v
            while adj:
                bit = adj & -adj
                edges[bit.bit_length()-1] |= 1 << k
                adj ^= bit
            edges.append(v)
            blocks.append(b)
            visit(s ^ b)
            blocks.pop()
            adj = edges.pop()
            while adj:
                bit = adj & -adj
                edges[bit.bit_length()-1] ^= 1 << k
                adj ^= bit
    visit(N-1)
    first_blocks.cache_clear()
    return out

Y = 1 << 100
minusB = [-(-1)**d * ((Y**(d+1)-1)//(Y-1)) for d in range(12)]

@cache
def H(D):
    # Top-column solve B H = Z. A retained s-set with k connected
    # blocks contributes m^(s-k) copies of the quotient upper interval.
    n = len(reps[D])
    result = [(-Y)**n] + [0]*n
    for J, a in induced(D).items():
        s = len(reps[J])
        for K, b in partitions(J).items():
            k = len(reps[K])
            if k == n:
                continue
            w = a*b*minusB[n-k]
            for i, c in enumerate(H(K)):
                result[s-k+i] += w*c
    while len(result) > 1 and not result[-1]:
        result.pop()
    return result

def genparts(n, lo=1):
    if not n:
        yield ()
    for i in range(lo, n+1):
        for rest in genparts(n-i, i):
            yield (i,)+rest

def theta(lengths):
    g = [0]*11
    v = 2
    for l in lengths:
        path = [0] + list(range(v, v+l-1)) + [1]
        v += l-1
        for a,b in zip(path, path[1:]):
            g[a] |= 1 << b
            g[b] |= 1 << a
    assert v == 11
    return intern(tuple(g))

def gamma(z):
    # At m=1 there are <=30 labels. There are <=2^11*30^11 flags,
    # and the absolute coefficient sum of a chain's kernel weight is
    # <=2^11. The bound also applies to each separate m-coefficient.
    assert 4**11 * 30**11 < Y//2
    h = []
    for _ in range(11):
        digit = (z+Y//2) % Y - Y//2
        h.append(digit)
        z = (z-digit)//Y
    assert not z and h == h[::-1]
    row = []
    for i in range(6):
        row.append(h[i])
        for j in range(11-2*i):
            h[i+j] -= row[-1]*comb(10-2*i,j)
    assert not any(h)
    return tuple(row)

lengths = sorted(L for p in genparts(9) for direct in (0,1)
                 if len(p)+direct >= 3
                 for L in [(1,)*direct + tuple(1+i for i in p)])
assert len(lengths) == 54
rows = {}
for i,L in enumerate(lengths, 1):
    for e,z in enumerate(H(theta(L))):
        if z:
            rows[L,e] = gamma(z)
    if i % 15 == 0:
        print("rank-11 theta multisets completed", i, flush=True)

t = sp.Symbol("t")
Q = sp.Rational
cuts = (1,2,10,59)
distinct = set(rows.values())
roots = []
for g in distinct:
    assert min(g[0],g[5]) > 0
    z = sp.Poly.from_list(g[::-1], t, domain=sp.ZZ).intervals(eps=Q(1,10**7))
    assert len(z) == 5 and all(b < 0 and m == 1 for (a,b),m in z)
    roots.append(z)
bounds = [(max(z[j-1][0][1] for z in roots),
           min(z[j][0][0] for z in roots)) for j in (3,4)]
print("theta multisets, nonzero rows, distinct", len(lengths),len(rows),len(distinct))
print("theta bounds j=3,4", bounds)
print("theta exact worst signed numerators", [
    min((-1)**j * sum(v*(-1)**i*b**(5-i) for i,v in enumerate(g)) for g in distinct)
    for j,b in enumerate(cuts)])
old = [(Q(-555,5123), Q(-199,5485)), (Q(-166,9629), Q(-6,2987))]
for i,j in enumerate((3,4)):
    left = max(old[i][0], bounds[i][0])
    right = min(old[i][1], bounds[i][1])
    c = Q(-1,cuts[j-1])
    print("full pooled gap", j, left, "<", c, "<", right)
    assert left < c < right
```

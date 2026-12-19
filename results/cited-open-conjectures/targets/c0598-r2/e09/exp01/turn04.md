```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import factorial, prod
import base64, zlib
import networkx as nx
import numpy as np

# Recheck the 50 reconstructed residuals on the forced C5 interface.
# Keep graph counts before game pruning distinct from counts after it.
data = b'c-mdju?oU46h`6Qm&zqI(b5KMTS!1KLnsY6)VTTf;-WbnKM3b9y}jzkW=Tc8b++T7ujn^0y()HoZozm1caQVwM|07uETA30b_F{NI&xsD`sOdw6D+2p(WOpV?MRfTsP3S>fYTYANzccTsT9c#%ylX#>;{FO6O<#f0?Up<Y7!~ou5eelE8G>9r8MM`M2bfV8W#-p1+8~RKmLrvcJ*NKAMf?$g#'
lines = zlib.decompress(base64.b85decode(data)).splitlines()
assert len(set(lines)) == len(lines) == 50

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A, m):
    b = 1 << len(A)
    return tuple(a | (b if (m >> i) & 1 else 0) for i,a in enumerate(A)) + (m,)

def paths(A, stop=True):
    def ext(v, free, left):
        choices = A[v] & free
        if left == 1:
            return choices.bit_count()
        free &= ~A[v]
        total = 0
        for w in bits(choices):
            total += ext(w, free, left-1)
            if stop and total:
                break
        return total
    total = 0
    for v in range(len(A)):
        total += ext(v, ((1 << len(A))-1) ^ (1 << v), 5)
        if stop and total:
            return True
    if stop:
        return False
    assert total % 2 == 0
    return total // 2

def game3(A):
    # Ordered cop triples, allowing repeats. The AND over legal cop moves
    # factors into independent ANDs along the three cop-coordinate axes.
    n = len(A)
    N = np.array([a | (1 << i) for i,a in enumerate(A)], dtype=np.uint32)
    full = np.uint32((1 << n)-1)
    W = full ^ (N[:,None,None] | N[None,:,None] | N[None,None,:])
    split = n//2
    def table(seq):
        out = np.zeros(1 << len(seq), dtype=np.uint32)
        for i,v in enumerate(seq):
            out[1<<i:2<<i] = out[:1<<i] | v
        return out
    lo, hi = table(N[:split]), table(N[split:])
    opts = [list(bits(int(m))) for m in N]
    while True:
        reply = lo[W & ((1 << split)-1)] | hi[W >> split]
        for axis in range(3):
            X = np.moveaxis(reply, axis, 0)
            reply = np.moveaxis(np.stack([np.bitwise_and.reduce(X[o],axis=0)
                                           for o in opts]), 0, axis)
        new = W & reply
        if np.array_equal(new, W):
            return W
        W = new

stats, unary, depth = Counter(), Counter(), Counter()
for line in lines:
    G = nx.from_graph6_bytes(line)
    H = tuple(sum(1 << j for j in G[i]) for i in range(13))
    # All have both empty distinguishing seeds; either seed-to-seed
    # edge choice is a P6-free induced partial graph.
    for xy in (0,1):
        B = H + (0,)*5
        B = list(B)  # g=13, x=14, y=15, u=16, v=17
        for i,j in [(13,14),(13,15),(14,16),(15,17),(16,17)]+([(14,15)] if xy else []):
            B[i] |= 1 << j
            B[j] |= 1 << i
        assert not paths(B)
        stats["P6-free two-empty-seed partial graphs"] += 1

    # A single nonempty entrance with a pair footprint: H + z + g.
    # This is an induced subgraph of every surviving C5-interface layout.
    F = []
    for a,b in combinations(range(13),2):
        m = (1 << a) | (1 << b)
        if max(H[a].bit_count(), H[b].bit_count()) < 7 and not paths(add(add(H,m),1<<13)):
            F.append(m)
    unary[len(F)] += 1

    # Label the C5 cyclically as g,x,u,v,y. All future z's are
    # independent, adjacent to the entire cycle, and have footprints in F.
    cycle = sum(1 << i for i in range(13,18))
    B = H + tuple((1 << (13+(j-1)%5)) | (1 << (13+(j+1)%5)) for j in range(5))
    def fill(A, start, chosen):
        depth[len(chosen)] += 1
        if len(chosen) == 5:
            assert max(m.bit_count() for m in A) == 7 and paths(A,False) == 0
            wt = factorial(5)//prod(factorial(k) for k in Counter(chosen).values())
            W = game3(A)
            win = not np.all(W)
            stats["P6-free completions (footprint multisets; fixed H labels)"] += 1
            stats["P6-free completions (ordered footprints; fixed H labels)"] += wt
            stats["unrestricted three-cop wins (ordered)"] += wt*win
            if not win:
                print("COUNTEREXAMPLE adjacency masks:", A)
                print("W in lexicographic unordered-triple order:",
                      [int(W[c]) for c in combinations_with_replacement(range(23),3)])
            return
        for j in range(start,len(F)):
            m = F[j]
            if any(A[v].bit_count() >= 7 for v in bits(m)):
                continue
            B1 = add(A, cycle | m)
            if not paths(B1):
                fill(B1,j,chosen+(j,))
    fill(B,0,())
print("Residuals by number of degree-compatible P6-free pair footprints:", sorted(unary.items()))
print("Surviving partial footprint multisets by depth 0..5:", [depth[i] for i in range(6)])
print("Raw completion counts and game outcomes:", dict(stats))
```

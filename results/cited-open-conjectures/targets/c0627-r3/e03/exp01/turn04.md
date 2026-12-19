```python
import itertools as it
import math
import time
from collections import Counter
import numpy as np

# Can any of the 95 surviving 25-vertex cores reach length 35 by repetitions?
# A 26th distinct Boolean vertex was already ruled out. Grow all repetitions
# on the retained support; reject a child if any one-copy deletion failed.
def cube(v):
    return sum(((v >> j) & 1) << (2*j) for j in range(5))

A = np.arange(1024, dtype=np.intp)
neg = A ^ ((A & 341) << 1)
sub = A[None,:] ^ neg[:,None] ^ ((A[None,:] & neg[:,None] & 341) << 1)

def coefficient(V,t):
    D = np.zeros((21,4,4,4,4,4),dtype=np.int64)
    D[(0,)*6] = 1
    for i,v in enumerate(V):
        g = cube(v) ^ (((t >> i) & 1) << 9)
        h = min(i+1,20)
        D[1:h+1] += np.roll(D[:h],tuple((g >> (2*j)) & 3 for j in range(5)),
                             axis=(1,2,3,4,5))
    return int(D[(20,0,0,0,0,0)])

def lift(V, initial=0):
    n = len(V)
    P = [cube(v) for v in V]
    planes = [sum(((v >> j) & 1) << i for i,v in enumerate(V)) for j in range(5)]
    D = np.empty((n+1,1024),dtype=np.uint32)
    D[0].fill(0)
    D[0,0] = 1
    basis, equations, t = {}, [], initial
    for _ in range(n+1):
        G = [g ^ (((t >> i) & 1) << 9) for i,g in enumerate(P)]
        for i,g in enumerate(G):
            D[i+1] = D[i] | (D[i][sub[g]] << 1)
            flags = int(D[i+1,0]) & 0x100010
            if flags:
                break
        else:
            return t
        k = 4 if flags & 16 else 20
        m = u = 0
        for j in range(i,-1,-1):
            if not ((int(D[j,u]) >> k) & 1):
                m |= 1 << j
                u = int(sub[G[j],u])
                k -= 1
        assert k == u == 0 and m.bit_count() in (4,20)
        assert all((m&a).bit_count()%4 == 0 for a in planes[:4])
        z = (m&planes[4]).bit_count()
        assert z%2 == 0
        row, rhs, trace = m, 1 ^ ((z//2)&1), 1 << len(equations)
        assert (t&m).bit_count()%2 != rhs
        equations.append((row,rhs))
        while row and (p := row.bit_length()-1) in basis:
            v,e,c = basis[p]
            row ^= v
            rhs ^= e
            trace ^= c
        if not row:
            lhs = d = 0
            for j,(v,e) in enumerate(equations):
                if trace >> j & 1:
                    lhs ^= v
                    d ^= e
            assert lhs == 0 and rhs == d == 1
            return None
        basis[row.bit_length()-1] = row,rhs,trace
        t = 0
        for p,(v,e,_) in sorted(basis.items()):
            if (v&t).bit_count()%2 != e:
                t |= 1 << p
    raise AssertionError("rank bound exceeded")

p = np.array([[sum(((x >> order[j]) & 1) << j for j in range(4)) ^ f
               for x in range(16)]
              for order in it.permutations(range(4)) for f in range(16)],dtype=np.intp)
perm = np.zeros((len(p),65536),dtype=np.uint16)
for j in range(16):
    z = 1 << j
    perm[:,z:2*z] = perm[:,:z] | (1 << p[:,j,None]).astype(np.uint16)
aff = np.array([sum((((x&a).bit_count() ^ c)&1) << x for x in range(16))
                for a in range(16) for c in range(2)],dtype=np.uint16)
by_size = [[m for m in range(65536) if m.bit_count() == s] for s in range(8)]

def cores():
    for d in range(4):
        seenD = set()
        for D in by_size[d]:
            if D in seenD:
                continue
            o = perm[:,D]
            seenD.update(map(int,o))
            g = np.flatnonzero(o == D)
            seenS = set()
            for S in by_size[7-2*d]:
                if S & D or S in seenS:
                    continue
                o = perm[g,S]
                seenS.update(map(int,o))
                gg = g[o == S]
                deltas = np.unique(aff & S)
                seenB = set()
                B = S
                while True:
                    if B not in seenB:
                        orbit = np.unique(perm[gg,B,None] ^ deltas[None,:])
                        seenB.update(map(int,orbit))
                        V = tuple(x for x in range(32) if not
                                  ((D >> (x%16) & 1) or
                                   (S >> (x%16) & 1 and (B >> (x%16) & 1) == x//16)))
                        assert len(V) == 25
                        yield V,(len(p)//len(gg))*len(orbit)
                    if B == 0:
                        break
                    B = (B-1) & S

start = time.monotonic()
frontier = {}
weights = {}
for V,w in cores():
    weights[V] = w
    t = lift(V)
    if t is not None:
        frontier[V] = {():t}
assert len(weights) == 684 and sum(weights.values()) == math.comb(32,7)
assert len(frontier) == 95 and sum(weights[V] for V in frontier) == 450144
print("Replayed all 684 support orbits; exactly 95 extendible candidates at length 25.",flush=True)
for n in range(26,36):
    nxt = {}
    calls = live = labelled = 0
    proof_example = None
    for V,parents in frontier.items():
        children = {}
        for E,old_t in parents.items():
            for x in V:
                if E and x < E[-1]:
                    continue
                F = E+(x,)
                if any(F[:j]+F[j+1:] not in parents for j in range(len(F)-1)
                       if F[j] != F[j+1]):
                    continue
                if time.monotonic()-start > 235:
                    print("Partial layer",n,"lift systems tested",calls,
                          "jointly avoiding tables found so far",live,flush=True)
                    raise SystemExit
                calls += 1
                t = lift(V+F,old_t)
                if t is not None:
                    children[F] = t
                    live += 1
                    labelled += weights[V]
                    if proof_example is None:
                        proof_example = (tuple(x for x in range(32) if x not in V),
                                         F,hex(t),coefficient(V+F,t))
                        assert proof_example[-1] == 0
                    if n == 35:
                        assert coefficient(V+F,t) == 0
                        terms = [tuple((v >> j) & 1 for j in range(4)) +
                                 (((v >> 4)&1) + 2*((t >> i)&1),)
                                 for i,v in enumerate(V+F)]
                        print("COUNTEREXAMPLE:",terms,"exact N20 = 0",flush=True)
                        raise SystemExit
        if children:
            nxt[V] = children
    print("Length",n,"lift systems tested",calls,"live support orbits",len(nxt),
          "live extensions on representatives",live,"labelled live tables",labelled,
          "sample (deleted vertices, appended vertices, indexed lift mask, N20)",
          proof_example,flush=True)
    if not nxt:
        break
    frontier = nxt
```

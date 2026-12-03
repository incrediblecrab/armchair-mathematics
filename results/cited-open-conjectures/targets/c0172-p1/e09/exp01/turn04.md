```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
import networkx as nx

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def canon(A, roles):
    # Return the lower triangle as an integer, in canonical order within roles.
    def visit(cells):
        while True:
            out = []
            for B in cells:
                buckets = {}
                for x in bits(B):
                    sig = tuple((A[x] & C).bit_count() for C in cells)
                    buckets[sig] = buckets.get(sig, 0) | (1 << x)
                out.extend(buckets[t] for t in sorted(buckets))
            if len(out) == len(cells):
                break
            cells = out
        if all(B & (B-1) == 0 for B in cells):
            p = [B.bit_length()-1 for B in cells]
            return sum(((A[x] >> p[j]) & 1) << (i*(i-1)//2+j)
                       for i,x in enumerate(p) for j in range(i))
        i = min((i for i,B in enumerate(cells) if B & (B-1)),
                key=lambda i: cells[i].bit_count())
        B = cells[i]
        reps = []
        vals = []
        for x in bits(B):
            if any(not ((A[x]^A[y]) & ~((1<<x)|(1<<y))) for y in reps):
                continue
            reps.append(x)
            vals.append(visit(cells[:i] + [1<<x, B^(1<<x)] + cells[i+1:]))
        return min(vals)
    return visit([m for m in roles if m])

def graph(A):
    G = nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from((x,y) for x,p in enumerate(A) for y in bits(p) if x<y)
    return G

def attach(A,S):
    b = 1 << len(A)
    return tuple(p | (b if S>>i&1 else 0) for i,p in enumerate(A)) + (S,)

atlas = nx.graph_atlas_g()
def atlas_level(n):
    return [tuple(sum(1<<j for j in G[i]) for i in range(n))
            for G in atlas if len(G)==n and nx.check_planarity(G)[0]]

def grow_planars(base,n):
    # A minimum-degree vertex of a planar n-vertex graph has degree
    # at most floor((6n-12)/n); its deletion is a planar parent.
    seen, ans = set(), []
    for A in base:
        for S in range(1<<(n-1)):
            d = S.bit_count()
            if d > (6*n-12)//n or any(p.bit_count()+((S>>i)&1)<d
                                       for i,p in enumerate(A)):
                continue
            B = attach(A,S)
            if sum(p.bit_count() for p in B) > 6*n-12:
                continue
            key = canon(B, [(1<<n)-1])
            if key not in seen:
                seen.add(key)
                if nx.check_planarity(graph(B))[0]:
                    ans.append(B)
    return ans

L7 = atlas_level(7)
check = grow_planars(atlas_level(6),7)
assert {canon(A,[127]) for A in check} == {canon(A,[127]) for A in L7}
L8 = grow_planars(L7,8)
print("unmarked planar parents including disconnected, orders 7,8:",
      len(L7),len(L8),flush=True)

n = 9
words = [()]
for i in range(n):
    words = [w+(c,) for w in words
             for c in range(min(3,max(w,default=-1)+1)+1)]
full = (1<<len(words))-1
neq = {(i,j):sum(1<<k for k,w in enumerate(words) if w[i]!=w[j])
       for i,j in combinations(range(n),2)}

@lru_cache(None)
def rainbow(S):
    m = full
    for e in combinations(bits(S),2):
        m &= neq[e]
    return m

@lru_cache(None)
def target_ok(S):
    m = 0
    for T in combinations(bits(S),3):
        m |= rainbow(sum(1<<x for x in T))
    return m

def components(A):
    rem = (1<<len(A))-1
    while rem:
        U = rem & -rem
        old = 0
        while U != old:
            old,U0 = U,U
            for i in bits(U0):
                U |= A[i]
        yield U
        rem ^= U

sets = [s for s in range(256) if s.bit_count() in (4,5)]
seen, reduced = set(), set()
h, hist = Counter(), Counter()
for A in L8:
    cs = list(components(A))
    e = sum(p.bit_count() for p in A)//2
    for S in sets:
        d = S.bit_count()
        if e+d > 21 or any(not S&C for C in cs):
            continue
        B = attach(A,S)
        target = 1<<8
        m = target_ok(S)
        P = [(x,rainbow(p)) for x,p in enumerate(B) if p.bit_count() in (2,3)]
        h["eligible extensions",d] += 1
        for x,b in P:
            m &= b
            if not m:
                break
        if m:
            continue
        key = canon(B,[target,255])
        if key in seen:
            continue
        seen.add(key)
        if not nx.check_planarity(graph(B))[0]:
            continue
        h["blocked pointed planar graphs",d] += 1
        mins = []
        for k in range(len(P)+1):
            for J in combinations(range(len(P)),k):
                guards = sum(1<<P[j][0] for j in J)
                if any(Q & guards == Q for Q in mins):
                    continue
                m = full
                for j in J:
                    m &= P[j][1]
                if m & target_ok(S):
                    continue
                mins.append(guards)
                hist[d,k,bool(m)] += 1
                locked = guards | target
                R = tuple(p if locked>>x&1 else p & locked for x,p in enumerate(B))
                live = sum(1<<x for x,p in enumerate(R) if p)
                # Isolated vertices and free-free edges are unnecessary for
                # this certificate. An impossible reduced core rules out all
                # extensions with the same locked stars.
                z = canon(R,[target,guards,live & ~locked])
                reduced.add((live.bit_count(),k,z))
print("order 9 counts:",dict(sorted(h.items())))
print("minimal guard sets (degree,guards,H-colorable):",dict(sorted(hist.items())))
print("distinct incidence-reduced cores by (order,guards):",
      dict(sorted(Counter((a,b) for a,b,_ in reduced).items())))
print("reduced cores (order,k,lower-triangle code; target 0, guards 1..k):",
      sorted(reduced),flush=True)
```

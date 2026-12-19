```python
from itertools import permutations, product, combinations
from collections import Counter

def match(labels):
    if not labels:
        yield ()
        return
    a = labels[0]
    for j in range(1, len(labels)):
        for tail in match(labels[1:j] + labels[j+1:]):
            yield ((a, labels[j]),) + tail

M = list(match(tuple(range(1, 9))))
n = len(M)
assert n == 105 and M == sorted(M)
idx = {m: i for i, m in enumerate(M)}
V = (1 << n) - 1
B = [1 << i for i in range(n)]
cross = [sum(a <= 4 < b for a, b in m) for m in M]
roots = [cross.index(t) for t in (0, 2, 4)]
partner = []
for m in M:
    p = [0]*9
    for a,b in m:
        p[a],p[b] = b,a
    partner.append(p)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def cycle_type(i,j):
    p,q = partner[i],partner[j]
    seen = set()
    sizes = []
    for a in range(1,9):
        if a in seen:
            continue
        x, use_p, length = a, True, 0
        while x not in seen:
            seen.add(x)
            x = (p if use_p else q)[x]
            use_p = not use_p
            length += 1
        assert x == a and use_p
        sizes.append(length)
    return tuple(sorted(sizes,reverse=True))

# Low-to-high bits: 62 equal, 62 unequal, 44 equal, 44 unequal, 8 equal, 8 unequal.
types = [(6,2),(4,4),(8,)]
layers = [[0]*n for _ in range(7)]
for i,j in combinations(range(n),2):
    t = cycle_type(i,j)
    l = 6 if t == (4,2,2) else 2*types.index(t) + int(cross[i]!=cross[j])
    layers[l][i] |= B[j]
    layers[l][j] |= B[i]
print("undirected layer sizes (bits 0..5, flips):",
      [sum(s.bit_count() for s in row)//2 for row in layers])
base = [s|b for s,b in zip(layers[6],B)]
print("base closed-neighborhood sizes and max distinct intersection:",
      sorted({s.bit_count() for s in base}), max((x&y).bit_count() for x,y in combinations(base,2)))

graphs = []
for mask in range(64):
    A = layers[6].copy()
    for l in bits(mask):
        A = [a|s for a,s in zip(A,layers[l])]
    graphs.append(A)

# One representative per orbit of the first ordered pair under S4 x S4.
group = []
for r,b in product(permutations(range(1,5)), permutations(range(5,9))):
    g = (0,) + r + b
    group.append(tuple(idx[tuple(sorted(tuple(sorted((g[a],g[d]))) for a,d in m))] for m in M))
assert set().union(*({g[u] for g in group} for u in roots)) == set(range(n))
seconds = {}
for u in roots:
    stab = [g for g in group if g[u] == u]
    seconds[u] = [v for v in range(n) if v != u and min(g[v] for g in stab)==v]

def path7(A):
    def extend(path,allowed):
        v = path[-1]
        opts = A[v] & allowed
        if not opts:
            return None
        if len(path)==6:
            return path+(next(bits(opts)),)
        rest = allowed & ~(A[v]|B[v])
        for w in bits(opts):
            ans = extend(path+(w,),rest)
            if ans is not None:
                return ans
    for u in roots:
        for v in seconds[u]:
            if A[u] & B[v]:
                ans = extend((u,v), V & ~(A[u]|B[u]))
                if ans is not None:
                    return ans

def induces(A,path):
    return len(set(path))==7 and all(
        bool(A[path[i]] & B[path[j]]) == (j==i+1) for i,j in combinations(range(7),2))

witness = {}
free = []
for mask,A in enumerate(graphs):
    p = path7(A)
    if p is None:
        free.append(mask)
    else:
        assert induces(A,p)
        witness[p] = {m for m,G in enumerate(graphs) if induces(G,p)}
print("P7-free masks (decimal):", free, flush=True)

def compress(certs,targets):
    todo = set(targets)
    while todo:
        key = max(certs, key=lambda x:len(certs[x]&todo))
        covered = certs[key]&todo
        assert covered
        print(key, ":", sorted(covered))
        todo -= covered

print("P7 certificates: matching indices : masks")
compress(witness,set(range(64))-set(free))

def cover(H,need,allowed,k):
    if not need:
        return ()
    if k==1:
        possible = allowed
        for v in bits(need):
            possible &= H[v]
            if not possible:
                return None
        return (next(bits(possible)),)
    pivot = min(bits(need),key=lambda v:(H[v]&allowed).bit_count())
    options = H[pivot]&allowed
    for u in bits(options):
        allowed ^= B[u]
        tail = cover(H,need & ~H[u],allowed,k-1)
        if tail is not None:
            return (u,)+tail

def covered(H,D):
    s = 0
    for u in D:
        s |= H[u]
    return s

dom = {}
local = {}
for m in free:
    H = [s|b for s,b in zip(graphs[m],B)]
    D = None
    for k in range(1,5):
        D = cover(H,V,V,k)
        if D is not None:
            break
    if D is not None:
        D = tuple(sorted(D))
        assert covered(H,D)==V
    dom[m] = D
    local[m] = []
    for r in roots:
        if D is not None:
            # Relabel the dominating set off r, yielding an explicit local cover.
            C = next(tuple(g[u] for u in D) for g in group if all(g[u]!=r for u in D))
        else:
            C = cover(H,H[r],V^B[r],4)
        if C is not None:
            assert len(C)<=4 and r not in C and H[r]&~covered(H,C)==0
        local[m].append(C)
print("domination numbers (None means >4):",
      dict(Counter(None if D is None else len(D) for D in dom.values())))
print("masks with no initial dominating placement:", [m for m in free if dom[m] is None])
print("local cover exists for cross-counts 0,2,4:",
      dict(Counter(tuple(c is not None for c in local[m]) for m in free)))
for m in free:
    if dom[m] is None:
        print("non-dominated mask:",m,"local witnesses:",local[m])
print("winning initial placements: matching indices : masks")
domcert = {}
for D in set(dom.values())-{None}:
    domcert[D] = {m for m in free if covered([s|b for s,b in zip(graphs[m],B)],D)==V}
compress(domcert,[m for m in free if dom[m] is not None])
```

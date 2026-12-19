```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np
import networkx as nx

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def add(H, T):
    return tuple(m | (((T >> i) & 1) << len(H)) for i, m in enumerate(H)) + (T,)

def induced(H, p):
    return all(bool(H[x] & (1 << y)) == (j == i + 1)
               for i, x in enumerate(p) for j, y in enumerate(p) if j > i)

# Universal pair-footprint test. Write T={a,b}, and C for the robber's
# component of H-{a,b}. If C touches a, each component D of C-N(a) has
# a boundary vertex x in C adjacent to a. If x is mixed on D, choose an
# edge rt of D with xr present, xt absent: this is the "boundary" case.
#
# Start the cops at a,b. A robber not immediately caught is outside both
# closed neighborhoods. If C touches both a,b, choose boundary vertices
# x,y for its two components D_a,D_b; by the boundary test both see r.
# If a common neighbor x of a,b sees r, keep a fixed and move b to x.
# Otherwise move both cops to x,y. Enumerate EVERY possible uncaptured
# reply t in these cases. Passing at r is already covered by x.
#
# If C touches just a, a stays while b walks to a. The robber cannot
# leave C. Once the cops are stacked the boundary vertex dominates D,
# so moving one cop there wins. The case touching just b is symmetric.
def obstruction(name, labels, present, absent, extra=lambda H: True):
    n = len(labels)
    E = list(combinations(range(n), 2))
    def edges(s):
        return {tuple(sorted((labels.index(x), labels.index(y))))
                for x,y in s.split()}
    on, off = edges(present), edges(absent)
    assert not on & off
    free = sorted(set(E) - on - off)
    counts = Counter()
    for m in range(1 << len(free)):
        H = [0]*n
        for i,j in on | {free[k] for k in bits(m)}:
            H[i] |= 1 << j
            H[j] |= 1 << i
        if not extra(H):
            continue
        F = add(add(H, 3), 1 << n)  # z joined to a,b; g joined only to z
        found = any(induced(F, (n+1,n)+p) for p in permutations(range(n),4))
        counts["labelled_obstructions"] += 1
        counts["with_induced_P6_prefixed_gz"] += found
        assert found, (name,H)
    print(name, dict(counts))

obstruction("mixed boundary", "abxrt", "ax xr rt", "ar at xt")
obstruction("escape from (a,x)", "abxrt", "ax bx xr rt", "ar br at xt")
obstruction("escape from (x,y)", "abxyrt", "ax by xr yr rt",
            "ar br bx ay xt yt", lambda H: H[5] & 3 != 3)

# Reconstruct the exceptional open 40-edge class and its exact packing
# obstruction, independently from the first catalogue's labelling.
def has6(H):
    def go(x, allowed, left):
        opts = H[x] & allowed
        if left == 1:
            return bool(opts)
        nxt = allowed & ~H[x] & ~(1 << x)
        return any(go(v,nxt,left-1) for v in bits(opts))
    return any(go(i, ((1 << len(H))-1) ^ (1 << i),5) for i in range(len(H)))

def winning(H, r):
    # W[i,j] is a bitset of winning robber vertices on a cops' turn.
    U = (1 << r)-1
    N = [m | (1 << i) for i,m in enumerate(H)]
    moves = [list(bits(m)) for m in N]
    a = np.array([m & U for m in N],dtype=np.int32)
    W = a[:,None] | a[None,:]
    while not np.any(W == U):
        f = np.zeros_like(W)
        for i in range(r):
            f |= ((W & (N[i]&U)) == (N[i]&U)).astype(np.int32) << i
        x = np.stack([np.bitwise_or.reduce(f[J,:],axis=0) for J in moves])
        y = np.stack([np.bitwise_or.reduce(x[:,J],axis=1) for J in moves],axis=1)
        V = W | y
        if np.array_equal(V,W):
            return False
        W = V
    return True

def key(H,I):
    return sum(((H[x] >> y) & 1) << j for j,(x,y) in enumerate(combinations(I,2)))

bad4, bad5 = {}, {}
for p in permutations(range(6)):
    H = [0]*6
    for x,y in zip(p,p[1:]):
        H[x] |= 1 << y
        H[y] |= 1 << x
    bad5.setdefault(key(H,range(5)),set()).add(H[5])
for p in permutations(range(4)):
    H = [0]*4
    for x,y in zip(p,p[1:]):
        H[x] |= 1 << y
        H[y] |= 1 << x
    bad4.setdefault(key(H,range(4)),set()).add(1 << p[0])

def extensions(H, allowed, rooted=False):
    n = len(H)
    top = (1 << (1 << n))-1
    live = sum(1 << t for t in allowed)
    V = []
    for i in range(n):
        d = 1 << i
        m = ((1 << d)-1) << d
        for j in range(i+1,n):
            m |= m << (1 << j)
        V.append((top ^ m,m))
    tables = [(4,bad4),(5,bad5)] if rooted else [(5,bad5)]
    for size,tab in tables:
        for I in combinations(range(n),size):
            for pattern in tab.get(key(H,I),()):
                block = live
                for j,i in enumerate(I):
                    block &= V[i][(pattern >> j)&1]
                live ^= block
    return list(bits(live))

def graph(H):
    G = nx.Graph()
    G.add_nodes_from(range(len(H)))
    G.add_edges_from((i,j) for i,m in enumerate(H) for j in bits(m) if i<j)
    return G

Cverts = [p for p in combinations(range(6),2) if p not in [(0,1),(2,3)]]
C = tuple(sum(1 << j for j,q in enumerate(Cverts) if not set(p)&set(q))
          for p in Cverts)
need = 40 - sum(m.bit_count() for m in C)//2
first = extensions(C, (t for t in range(1 << 13) if t.bit_count()<=need))
cat = []
for k,t in enumerate(first):
    for u in first[k:]:
        edge = need - t.bit_count() - u.bit_count()
        if edge not in (0,1):
            continue
        H = add(add(C,t),u | (edge << 13))
        if max(m.bit_count() for m in H) not in (6,7) or has6(H):
            continue
        G = graph(H)
        if not nx.is_connected(G) or any(nx.is_isomorphic(G,F) for _,F in cat):
            continue
        if not winning(H,15):
            cat.append((H,G))
print("40-edge distinct resistant classes in disjoint replacement generator",len(cat))
for H,G in cat:
    cap = [7-m.bit_count() for m in H]
    opts = [t for t in range(1 << 15) if 2 <= t.bit_count() <= 6
            and all(cap[i] for i in bits(t))]
    L = extensions(H,opts,rooted=True)
    live = []
    for t in L:
        F = add(add(H,t),1 << 15)
        assert not has6(F)
        if not winning(F,15):
            live.append(t)
    best = [()]
    def pack(start, chosen):
        if len(chosen)>len(best[0]):
            best[0] = tuple(chosen)
        for j in range(start,len(live)):
            vs = list(bits(live[j]))
            if all(cap[v] for v in vs):
                for v in vs: cap[v] -= 1
                pack(j,chosen+[j])
                for v in vs: cap[v] += 1
    pack(0,[])
    cut = min((sum(cap[i] for i in bits(s)),s.bit_count(),list(bits(s)))
              for s in range(1 << 15) if all(s&t for t in live))
    print("core labels 0..12",Cverts)
    print("H adjacency masks",H)
    print("legal count",len(L),"individually resistant footprints",[list(bits(t)) for t in live])
    print("capacities",cap,"maximum pack with repetitions",len(best[0]),best[0],
          "minimum capacity of a transversal",cut)
```

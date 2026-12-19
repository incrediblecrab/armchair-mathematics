```python
from itertools import combinations, permutations, combinations_with_replacement, product
from collections import Counter
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

V = range(16)
dirs = [1, 2, 4, 8, 15]
B = [sum(1 << (u ^ d) for d in dirs) for u in V]
D = [a | (1 << u) for u,a in enumerate(B)]
edges = [(u,v) for u,v in combinations(V,2) if B[u] >> v & 1]
assert len(edges) == 40
ij = list(combinations(range(5),2))

# All ways in which adding vertex 5 to a labelled five-vertex graph
# completes an induced P6. The key records all ten old edge decisions.
forbid = {}
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    E = {tuple(sorted(ab)) for ab in zip(p,p[1:])}
    key = sum(1 << j for j,ab in enumerate(ij) if ab in E)
    mask = sum(1 << u for u in range(5) if (u,5) in E)
    forbid.setdefault(key,set()).add(mask)
assert sum(map(len,forbid.values())) == 360

def key5(T):
    return sum(((B[T[i]] >> T[j]) & 1) << h for h,(i,j) in enumerate(ij))

valid = np.ones((2,)*16, dtype=bool)
for T in combinations(V,5):
    for m in forbid.get(key5(T),()):
        sl = [slice(None)]*16
        for i,v in enumerate(T):
            sl[15-v] = (m >> i) & 1
        valid[tuple(sl)] = False
domain = [int(x) for x in np.flatnonzero(valid.ravel()) if x]
N = len(domain)
index = {x:i for i,x in enumerate(domain)}
assert N == 2415
def bitset(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")
def unpack(x,n):
    return np.unpackbits(np.frombuffer(x.to_bytes((n+7)//8,"little"),dtype=np.uint8),
                         bitorder="little")[:n].astype(bool)
Tarr = np.array(domain,dtype=np.int32)
col = [bitset((Tarr >> v) & 1) for v in V]
ALL = (1 << N) - 1

gens = [[x ^ d for x in V] for d in dirs[:4]]
for i in range(4):
    image = dirs[:]
    image[i],image[i+1] = image[i+1],image[i]
    p = []
    for x in V:
        z = 0
        for j in bits(x):
            z ^= image[j]
        p.append(z)
    gens.append(p)
gidx = []
for p in gens:
    s = np.array([index[sum(1 << p[v] for v in bits(m))] for m in domain])
    assert np.array_equal(s[s],np.arange(N))
    gidx.append(s)
def orbit(i):
    seen = {i}
    q = [i]
    for j in q:
        for s in gidx:
            h = int(s[j])
            if h not in seen:
                seen.add(h)
                q.append(h)
    return seen

orbits = {}
todo = set(range(N))
while todo:
    i = min(todo)
    O = orbit(i)
    orbits[i] = len(O)
    todo -= O

# Order 19--21 unrestricted induced-Clebsch extensions: count how many
# core edges a nonempty trace can avoid. Outside a core edge's two closed
# neighborhoods, the core induces 3K2. A hole mixing core and exterior
# needs at least two distinct exterior vertices with nonempty traces:
# one boundary vertex alone would separate the two portions of the cycle.
avoid = [sum(1 << j for j,(u,v) in enumerate(edges)
             if not ((m >> u | m >> v) & 1)) for m in domain]
edgefull = (1 << 40) - 1
print("nonempty_trace_edge_avoidance",dict(sorted(Counter(a.bit_count() for a in avoid).items())))
print("max_incidence_with_five_nonempty_traces",5*max(a.bit_count() for a in avoid),
      "required_if_at_most_two_empty_traces",80)
# With at most five extras and >=3 empty traces, at most two traces touch
# the core. For two nonempty + three empty, a core edge meeting both leaves
# only three exterior vertices, all disconnected from the residual core.
no_common_hit = sum(size * sum((a | avoid[i]) == edgefull for a in avoid)
                    for i,size in orbits.items())
print("ordered_nonempty_trace_pairs_without_a_core_edge_meeting_both",no_common_hit)

# With a single nonempty trace x, every connected extension with empty
# traces has x adjacent to at least one empty-trace vertex. For <=4 empties,
# guarding x therefore leaves <=3 of them, disconnected from the core.
# Every guard pair (x,u) would need a hole entirely in core - T - N[u].
def is_hole(T):
    m = sum(1 << v for v in T)
    if any((B[v] & m).bit_count() != 2 for v in T):
        return False
    seen = f = m & -m
    while f:
        q = 0
        for v in bits(f):
            q |= B[v]
        f = q & m & ~seen
        seen |= f
    return seen == m
H = [sum(1 << v for v in T) for k in (4,5,6)
     for T in combinations(V,k) if is_hole(T)]
anti = [[h for h in H if not h & d] for d in D]
one_ok = [domain[i] for i in orbits if all(any(not (h & domain[i]) for h in hs) for hs in anti)]
print("single_attachment_trace_representatives_passing_all_mixed_guard_pairs",one_ok,flush=True)

# Branch with arbitrarily many exterior vertices, all touching the core.
# Compute EXACTLY which two nonempty traces can be adjacent on a P6-free
# two-vertex extension. This gives an upper game for a robber on any such
# graph: the robber may change to ANY compatible type, present or not.
quads = []
for Q in combinations(V,4):
    low = sum(((B[Q[i]] >> Q[j]) & 1) << h for h,(i,j) in enumerate(ij) if j<4)
    qmask = sum(1 << v for v in Q)
    pat = {}
    for m in (0,1,2,4,8):
        bs = ALL
        for j,v in enumerate(Q):
            bs &= col[v] if m >> j & 1 else ~col[v]
        pat[m] = bs
    quads.append((Q,low,qmask,pat))
place = [ij.index((i,4)) for i in range(4)]
adj = np.zeros((N,N),dtype=bool)
for i in orbits:
    x = domain[i]
    good = ALL
    for Q,low,_,pat in quads:
        key = low | sum(((x >> v) & 1) << place[j] for j,v in enumerate(Q))
        for m in forbid.get(key,()):
            if m & 16:
                good &= ~pat[m ^ 16]
    adj[i] = unpack(good,N)
    q = [i]
    seen = {i}
    for t in q:
        for s in gidx:
            j = int(s[t])
            if j not in seen:
                seen.add(j)
                q.append(j)
                adj[j] = adj[t,s]
assert np.array_equal(adj,adj.T)
print("extension_types",N,"orbits",len(orbits),"compatible_ordered_edge_types",int(adj.sum()),
      "same_type_edges_allowed",int(np.trace(adj)),flush=True)

# Cops are restricted to actual core vertices. Core robber locations are
# distinguished from exterior types, and every position permits passing.
R = [d | (c << 16) for d,c in zip(D,col)]
R += [x | ((bitset(adj[i]) | (1 << i)) << 16) for i,x in enumerate(domain)]
cop = list(combinations_with_replacement(V,3))
cidx = {c:i for i,c in enumerate(cop)}
nb = [tuple(bits(d)) for d in D]
moves = [tuple(sorted({cidx[tuple(sorted(t))] for t in product(nb[u],nb[v],nb[w])}))
         for u,v,w in cop]
FULL = (1 << (16+N)) - 1
E = [FULL & ~(R[u] | R[v] | R[w]) for u,v,w in cop]
hist = []
while True:
    hist.append((sum(x.bit_count() for x in E),sum(bool(x) for x in E)))
    reply = []
    for m in E:
        a = 0
        for v in bits(m):
            a |= R[v]
        reply.append(a)
    F = []
    for x,opts in zip(E,moves):
        for j in opts:
            x &= reply[j]
            if not x:
                break
        F.append(x)
    if E == F:
        break
    E = F
print("CORE_ONLY_UPPER_GAME_(states,covered_unordered_openings)",hist,
      "total_openings",len(cop),
      "first_cop_winning_opening",next((c for c,m in zip(cop,E) if not m),None))
if any(E):
    used = 0
    for m in E:
        used |= m
    print("upper_game_surviving_core_vertices",(used & 65535).bit_count(),
          "surviving_external_types_by_weight",dict(sorted(Counter(
              domain[i].bit_count() for i in bits(used >> 16)).items())),
          "upper_game_evasion_is_not_a_graph_certificate")
```

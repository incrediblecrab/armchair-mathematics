```python
from itertools import combinations
from collections import defaultdict, Counter
import base64, zlib, time
import networkx as nx

# Recover more of the 44-vertex inventory to test mixed rings, without
# repeating any packing-colorability test on a two-fragment gluing.
seeds = [
    'kgAQpW??K?`????H?Ao?U?G??A???G??C??H??A???G???Q???E???J????????@???OC???A?????????@G????U????Ao???@??????O?????@G?????_????@G?????O?????@??????AO_?????o?????@W',
    'kgAQpW??G?_????H?Ao?U?G??A???K??C??H??A???G???QA??E???J????????@G???C?G???????????@G????U????Ao???@??????O?????@C?????_????@G?????O?????@??????AO?G????o?????@W',
    'k`c?@GUAo??@O@??????Q?@W?Ao?????C?G@??G???????Q???U???J???O????O????C_???G???@G???@?????O????AOC???B?????UO???????????o?????GG???????O?????????AO?????Ao?????@W'
]
def edge(u,v):
    return min(u,v), max(u,v)

def adjbits(G):
    return [sum(1<<w for w in G[v]) for v in range(len(G))]

def members(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length()-1
        bits ^= b

def matchings(A):
    partner = [-1]*len(A)
    def visit(U):
        if not U:
            yield partner
            return
        i = (U & -U).bit_length()-1
        U ^= 1<<i
        for j in members(A[i]&U):
            partner[i],partner[j] = j,i
            yield from visit(U^(1<<j))
    yield from visit((1<<len(A))-1)

def odd_cycles(A,partner):
    U = (1<<len(A))-1
    odd = []
    while U:
        start = (U & -U).bit_length()-1
        i = start
        previous = -1
        cycle = []
        while True:
            cycle.append(i)
            U ^= 1<<i
            choices = A[i] ^ (1<<partner[i])
            if previous>=0:
                choices ^= 1<<previous
            j = (choices & -choices).bit_length()-1
            if j==start:
                break
            previous,i = i,j
        if len(cycle)%2:
            odd.append(cycle)
    return odd

def oddness_four(A):
    has_four = False
    for p in matchings(A):
        n = len(odd_cycles(A,p))
        if n<4:
            return False
        has_four |= n==4
    return has_four

def prune_pairs(A):
    # If two removed edges lie in different odd cycles of a four-odd
    # 2-factor, either reconnection merges those cycles into an even cycle.
    bad = set()
    for p in matchings(A):
        O = odd_cycles(A,p)
        if len(O)!=4:
            continue
        O = [[edge(i,j) for i,j in zip(c,c[1:]+c[:1])] for c in O]
        for x,y in combinations(O,2):
            bad.update((min(e,f),max(e,f)) for e in x for f in y)
    return bad

def cyclically_four(G):
    if not nx.is_connected(G):
        return False
    E = sorted(edge(u,v) for u,v in G.edges())
    masks = dict.fromkeys(E,0)
    for k,c in enumerate(nx.cycle_basis(G)):
        for u,v in zip(c,c[1:]+c[:1]):
            masks[edge(u,v)] |= 1<<k
    by = {v:k for k,v in masks.items()}
    if 0 in by or len(by)!=len(E):
        return False
    for e,f in combinations(E,2):
        g = by.get(masks[e]^masks[f])
        if g is not None and not (set(e)&set(f)&set(g)):
            return False
    return True

def invariant(G):
    return tuple(sorted(tuple(sorted(Counter(d.values()).items()))
                        for _,d in nx.all_pairs_shortest_path_length(G)))

parents = []
buckets = defaultdict(list)
moves = []
def add(G,origin):
    key = invariant(G)
    if any(nx.is_isomorphic(G,parents[i]) for i in buckets[key]):
        return False
    buckets[key].append(len(parents))
    parents.append(G)
    moves.append(origin)
    print('Parent',len(parents)-1,'from',origin,flush=True)
    return True

for i,s in enumerate(seeds):
    G = nx.from_graph6_bytes(s.encode())
    assert len(G)==44 and all(d==3 for _,d in G.degree())
    assert cyclically_four(G) and oddness_four(adjbits(G))
    add(G,('seed',(584,560,588)[i]))

start = time.monotonic()
i = 0
while i<len(parents) and len(parents)<31 and time.monotonic()-start<225:
    G = parents[i]
    A = adjbits(G)
    E = sorted(edge(u,v) for u,v in G.edges())
    bad = prune_pairs(A)
    tried = 0
    for e,f in combinations(E,2):
        if (e,f) in bad or not set(e).isdisjoint(f):
            continue
        a,b = e
        for c,d in (f,f[::-1]):
            if A[a]&(1<<c) or A[b]&(1<<d):
                continue
            B = A.copy()
            for u,old,new in ((a,b,c),(b,a,d),(c,d,a),(d,c,b)):
                B[u] ^= (1<<old)|(1<<new)
            def radius_two(v):
                bits = (1<<v)|B[v]
                for w in members(B[v]):
                    bits |= B[w]
                return bits.bit_count()
            if any(radius_two(v)!=10 for v in (a,b,c,d)):
                continue
            tried += 1
            if not oddness_four(B):
                continue
            H = G.copy()
            H.remove_edges_from((e,f))
            H.add_edges_from(((a,c),(b,d)))
            if cyclically_four(H):
                add(H,(i,a,b,c,d))
            if len(parents)==31:
                break
        if len(parents)==31 or time.monotonic()-start>=225:
            break
    print('Expanded',i,'switches needing oddness check',tried,
          'parents discovered',len(parents),flush=True)
    i += 1
print('Distinct eligible parents recovered:',len(parents))
print('Reconstruction: for (parent,a,b,c,d) delete ab,cd and add ac,bd.')
print('Moves:',moves)
data = '\n'.join(nx.to_graph6_bytes(G,header=False).decode().strip() for G in parents)
print('graph6 lines, zlib+base85:',base64.b85encode(zlib.compress(data.encode(),9)).decode())
```

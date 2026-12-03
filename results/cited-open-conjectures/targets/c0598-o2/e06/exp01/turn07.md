```python
import itertools as it
import networkx as nx
import numpy as np
from collections import Counter

codes = """0000000000000000000110001010000110000110010011010100101110100100111110001110001111110000000
0000000001001000100110101010011010000111000001000110111100101101101010101101001011001110000
0000010100100000001110010110010101000110010001001100111101010101101101001101001110001110000
0000000000000010001010010011010110010110101000111010000100110010111010101010101011010011000
0000000001001000100110101010100011011001011000110100011101100110011110100101001111001010000
0000000101011001001011010100000101010010101000100001111100011001101111000000111111000011000
0011000000000000000010000100010100110101110001010001101101011001000011111100001100111100000
0000000000000010011010101010101001011100011000111100011101110010101101101010001110101100000
0011000000000000000010000101010101011010010100101101001101010101000011110100001100111000001
0000111010110000010010100100100100000010010110100101011100100110110001111110001110001110000
0000000011001100100010100100010100110110001101001010101100110100101010010110011010101010100
0000010100100000001110001110011001010110011001010100101101010101001101000101011101001010100
0000010100100000001110010110010101100110010101001101001101010011001101000110101110001001010""".split()
graphs = [nx.from_graph6_bytes(tag) for tag in [b'M?C_X`BTBOOZdIiK?', b'M?CaC?NKqiTPrC{G?']]
for s in codes:
    assert len(s) == 91
    g = nx.empty_graph(14)
    g.add_edges_from((i,j) for c,(i,j) in zip(s,((i,j) for j in range(14) for i in range(j))) if c=="1")
    graphs.append(g)
assert len(graphs)==15
assert not any(nx.is_isomorphic(a,b) for a,b in it.combinations(graphs,2))

n = 14
N = 1 << n
FULL = N-1
universe = (1 << N)-1
on = [sum(1 << m for m in range(N) if m & (1 << i)) for i in range(n)]
def cube(required, forbidden):
    v = universe
    for i in required:
        v &= on[i]
    for i in forbidden:
        v &= ~on[i]
    return v

def evasion(g, k):
    closed = np.array([sum(1 << j for j in [i,*g[i]]) for i in range(n)],dtype=np.uint16)
    dil = np.zeros(N,dtype=np.uint16)
    for i in range(n):
        dil[1<<i:2<<i] = dil[:1<<i] | closed[i]
    s = np.full((n,)*k,FULL,dtype=np.uint16)
    for axis in range(k):
        dims = [1]*k
        dims[axis] = n
        s &= ~closed.reshape(dims)
    for _ in range(n*s.size+1):
        reach = dil[s]
        for axis in range(k):
            by_axis = np.moveaxis(reach,axis,0)
            reach = np.moveaxis(np.stack([np.bitwise_and.reduce(by_axis[[i,*g[i]]],axis=0)
                                          for i in range(n)]),0,axis)
        t = s & reach
        if np.array_equal(s,t):
            z = [int(s[c]).bit_count() for c in it.combinations_with_replacement(range(n),k)]
            return sum(z),sum(v>0 for v in z)
        s = t
    raise AssertionError("fixed point did not converge")

total = Counter()
for h,g in enumerate(graphs):
    assert nx.is_connected(g)
    assert all(not(set(g[i]) <= set(g[j])|{j}) for i,j in it.permutations(g,2))
    hits = 0
    for six in it.combinations(g,6):
        S = set(six)
        if sorted(len(S & g[i].keys()) for i in S)==[1,1,2,2,2,2] and nx.is_connected(g.subgraph(S)):
            hits += 1
    assert hits==0
    two = evasion(g,2)
    three = evasion(g,3)
    assert two[1]==105 and three==(0,0)

    # v-x-i-j-k-l is induced precisely when X contains i but misses j,k,l.
    bad4 = 0
    for i in g:
        for j in g[i]:
            for k in g[j]:
                if k==i or k in g[i]:
                    continue
                for l in g[k]:
                    if l in (i,j) or l in g[i] or l in g[j]:
                        continue
                    bad4 |= cube([i], [j,k,l])

    # For paths containing x but not v, deleting x leaves one or two paths.
    # Conversely, each choice of one endpoint per component describes exactly
    # the attachment pattern on these five vertices that reconstructs a P6.
    bad5 = 0
    for five in it.combinations(g,5):
        S = set(five)
        local = g.subgraph(S)
        comps = list(nx.connected_components(local))
        if len(comps)>2:
            continue
        if local.number_of_edges()!=5-len(comps) or max(dict(local.degree()).values())>2:
            continue
        ends = [[i for i in c if local.degree(i)<=1] for c in comps]
        for chosen in it.product(*ends):
            bad5 |= cube(chosen, S.difference(chosen))

    cap = sum(1 << i for i in g if g.degree(i)<6)
    allowed = [m for m in range(1,N) if not(m & ~cap) and m.bit_count()<=5]
    # Convert the global bitsets to byte arrays for indexed membership tests.
    def flags(b):
        return np.unpackbits(np.frombuffer(b.to_bytes(N//8,"little"),dtype=np.uint8),bitorder="little")
    caught4, caught = flags(bad4), flags(bad4|bad5)
    assert np.all(caught[allowed])
    surviving = [m for m in range(1,N) if not caught[m]]
    assert FULL in surviving
    free_min = min(m.bit_count() for m in surviving)
    capped_min = min((m.bit_count() for m in surviving if not (m & ~cap)),default=None)
    d = max(dict(g.degree()).values())
    n4 = int(caught4[allowed].sum())
    tag = nx.to_graph6_bytes(g,header=False).strip().decode()
    print(f"H={h} graph6={tag!r} d={d} two_states={two[0]} three_states={three[0]}"
          f" eligible={len(allowed)} v_endpoint_witness={n4} any_P6={len(allowed)}"
          f" min_P6free_attachment={free_min} cap_restricted_min={capped_min}",flush=True)
    total[d,"eligible"] += len(allowed)
    total[d,"endpoint"] += n4
    total[d,"cores"] += 1
print("totals:",dict(sorted(total.items())))
```

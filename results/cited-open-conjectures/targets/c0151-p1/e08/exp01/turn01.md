```python
from itertools import combinations
import networkx as nx

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def has_edge(R, s):
    return any(R[i] & s for i in bits(s))

def canonical(R):
    def rec(P):
        while True:
            Q = []
            for s in P:
                blocks = {}
                for i in bits(s):
                    sig = tuple((R[i] & t).bit_count() for t in P)
                    blocks[sig] = blocks.get(sig, 0) | 1 << i
                Q.extend(blocks[k] for k in sorted(blocks))
            if len(Q) == len(P):
                break
            P = Q
        options = [(s.bit_count(), j, s) for j, s in enumerate(P) if s & (s-1)]
        if not options:
            p = [s.bit_length()-1 for s in P]
            return tuple(sum(((R[i] >> k) & 1) << h for h,k in enumerate(p)) for i in p)
        _,j,s = min(options)
        seen = set()
        keys = []
        for i in bits(s):
            if R[i] in seen or (R[i] | 1 << i) in seen:
                continue
            seen.update((R[i], R[i] | 1 << i))
            keys.append(rec(P[:j] + [1 << i, s ^ (1 << i)] + P[j+1:]))
        return min(keys)
    return rec([(1 << len(R))-1])

def extend(R):
    N = len(R)
    full = (1 << N)-1
    for s in range(1 << N):
        d = s.bit_count()
        if d > 2*(N+1)//3 or any(R[i].bit_count()+((s>>i)&1) < d for i in range(N)):
            continue
        if any(not has_edge(R, s & R[i]) for i in bits(full ^ s)):
            continue
        explored = set()
        def visit(T):
            if T in explored:
                return
            explored.add(T)
            for i in bits(s):
                if T[i].bit_count()+1 < d:
                    return
                if any(not (s & T[i] & T[j]) for j in bits((R[i]^T[i]) & ((1<<i)-1))):
                    return
            for i in bits(s):
                h = s & T[i] & ((1<<i)-1)
                for j in bits(h):
                    kset = h & T[j] & ((1<<j)-1)
                    if kset:
                        k = (kset & -kset).bit_length()-1
                        for a,b in ((i,j),(i,k),(j,k)):
                            L = list(T)
                            L[a] ^= 1 << b
                            L[b] ^= 1 << a
                            yield from visit(tuple(L))
                        return
            G = tuple(T[i] | (((s>>i)&1) << N) for i in range(N)) + (s,)
            for i,row in enumerate(G):
                for j in bits(((1<<i)-1) & ~row):
                    if not has_edge(G, row & G[j]):
                        return
            yield G
        yield from visit(R)

def three_colorable(R):
    full = (1 << len(R))-1
    ind = [s for s in range(full+1) if not has_edge(R,s)]
    for i,s in enumerate(ind):
        for t in ind[i:]:
            if not has_edge(R, full & ~(s|t)):
                return True
    return False

def as_graph(R):
    G = nx.empty_graph(len(R))
    G.add_edges_from((i,j) for i,row in enumerate(R) for j in bits(row & ((1<<i)-1)))
    return G

parents = {(0,)}
for n in range(2,11):
    found, labelled = set(), set()
    for P in parents:
        for G in extend(P):
            if G not in labelled:
                labelled.add(G)
                found.add(canonical(G))
    parents = found
    print("order", n, "nonisomorphic K4-saturated graphs", len(parents), flush=True)

cores = sorted(R for R in parents if len(set(R)) == 10 and not three_colorable(R))
codes = [nx.to_graph6_bytes(as_graph(R),header=False).strip().decode() for R in cores]
print("twin-free non-3-colorable:", len(codes))
print("graph6 =", repr(codes))
known = nx.from_graph6_bytes(b"I?LT]^u}W")
print("research-log example index:", [i for i,R in enumerate(cores) if nx.is_isomorphic(known,as_graph(R))])
```

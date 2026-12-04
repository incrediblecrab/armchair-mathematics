```python
from collections import defaultdict
from functools import lru_cache
from importlib.util import find_spec
from itertools import combinations, combinations_with_replacement
from shutil import which
import networkx as nx

print("accelerators:", {p: which(p) for p in ("plantri", "geng", "nauty-geng", "cc")},
      {p: bool(find_spec(p)) for p in ("igraph", "pynauty", "planarity")}, flush=True)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def graph(A):
    G = nx.empty_graph(len(A))
    G.add_edges_from((i, j) for i, a in enumerate(A) for j in bits(a) if i < j)
    return G

def alpha_oracle(A):
    @lru_cache(None)
    def alpha(s):
        if not s:
            return 0
        b = s & -s
        return max(alpha(s ^ b), 1 + alpha(s & ~(b | A[b.bit_length()-1])))
    return alpha

@lru_cache(None)
def census(n, k):
    # All triangle-free planar subcubic isomorphism classes with alpha <= k.
    # Delete a minimum-degree x and its independent neighbors (the arms).
    if n < 0 or 3*n > 8*k:
        return ()
    if n == 0:
        return ((),)
    result, buckets = [], defaultdict(list)
    for d in range(min(3, n-1) + 1):
        m = n-d-1
        full = (1 << m)-1
        for A in census(m, k-1):
            deg = [a.bit_count() for a in A]
            if sum(max(0, d-e) for e in deg) > 2*d:
                continue
            if d == 3 and sum(3-e for e in deg) != 6:
                continue
            ports = [i for i in range(m) if deg[i] < 3]
            masks = [] if d >= 2 else [0]
            if d <= 2:
                masks.extend(1 << i for i in ports)
            masks.extend((1 << i) | (1 << j) for i,j in combinations(ports, 2)
                         if not (A[i] >> j) & 1)
            alpha = alpha_oracle(A)
            need = [sum(1 << i for i,e in enumerate(deg) if e+t < d)
                    for t in range(3)]
            cap2 = sum(1 << i for i,e in enumerate(deg) if e >= 2)
            cap3 = sum(1 << i for i,e in enumerate(deg) if e >= 1)
            for P in combinations_with_replacement(masks, d):
                once = twice = thrice = 0
                for p in P:
                    thrice |= twice & p
                    twice |= once & p
                    once |= p
                if (need[0] & ~once or need[1] & ~twice or need[2] & ~thrice
                        or twice & cap2 or thrice & cap3):
                    continue
                # With x selected we get 1+alpha(A). With x absent, only
                # selections of two or more arms can possibly exceed k.
                if any(2 + alpha(full & ~(a|b)) > k for a,b in combinations(P, 2)):
                    continue
                if d == 3 and 3 + alpha(full & ~once) > k:
                    continue
                B = list(A) + [p | (1 << (n-1)) for p in P] + [((1 << d)-1) << m]
                for t,p in enumerate(P):
                    for i in bits(p):
                        B[i] |= 1 << (m+t)
                B = tuple(B)
                cols = [b.bit_count() for b in B]
                for _ in range(3):
                    cols = [hash((cols[i], tuple(sorted(cols[j] for j in bits(b)))))
                            for i,b in enumerate(B)]
                key = tuple(sorted(cols))
                G = graph(B)
                if any(nx.is_isomorphic(G,F) for F in buckets[key]):
                    continue
                buckets[key].append(G)
                if nx.check_planarity(G)[0]:
                    result.append(B)
            alpha.cache_clear()
    return tuple(result)

def port_data(A):
    n = len(A)
    full = (1 << n)-1
    alpha = alpha_oracle(A)
    k = alpha(full)
    ports = [v for v,a in enumerate(A) if a.bit_count() < 3]
    assert all(a.bit_count() >= 2 for a in A)
    G = graph(A)
    trans = []
    for r in range(1, min(6, len(ports))+1):
        for S in combinations(ports, r):
            s = sum(1 << v for v in S)
            if any(s & t == t for t in trans) or alpha(full ^ s) == k:
                continue
            G.add_edges_from((n,v) for v in S)
            planar = nx.check_planarity(G)[0]
            G.remove_node(n)
            if planar:
                trans.append(s)
    pairs = 0
    for s,t in combinations(trans, 2):
        if s & t:
            continue
        G.add_edges_from((n,v) for v in bits(s))
        G.add_edges_from((n+1,v) for v in bits(t))
        pairs += int(nx.check_planarity(G)[0])
        G.remove_nodes_from([n,n+1])
    return len(ports), trans, pairs

cores = {}
for n in (8,16):
    all_tight = census(n, 3*n//8)
    cores[n] = [A for A in all_tight if nx.is_connected(graph(A))]
    print("order", n, "all tight", len(all_tight), "connected", len(cores[n]), flush=True)
    for A in cores[n]:
        p, T, z = port_data(A)
        print(nx.to_graph6_bytes(graph(A), header=False).decode().strip(),
              "ports", p, "minimal planar transversal masks", [hex(t) for t in T],
              "disjoint jointly planar pairs", z, flush=True)

# Every component is tight separately, hence has order divisible by eight.
# These are all disconnected order-24 cores. A minimal transversal in a
# disjoint union is confined to one component, since maximum sets factor.
for parts in ([(A,B) for A in cores[8] for B in cores[16]]
              + list(combinations_with_replacement(cores[8], 3))):
    data = [port_data(A) for A in parts]
    same = sum(z for _,_,z in data)
    different = sum(len(x[1])*len(y[1]) for x,y in combinations(data, 2))
    print("disconnected core", [nx.to_graph6_bytes(graph(A), header=False).decode().strip()
                                for A in parts],
          "minimal jointly planar transversal pairs: same component", same,
          "different components", different, flush=True)
```

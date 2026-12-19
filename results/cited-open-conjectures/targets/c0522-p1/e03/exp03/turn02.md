```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from math import comb, prod
from shutil import which
import networkx as nx

print("Local compiler:", which("g++") or which("clang++"), flush=True)

# For n=mp, m<p and p prime, a Sylow p-subgroup of any transitive
# permutation group has m orbits of size p: the orbit sizes are divisible
# by p (use a point stabilizer) and p^2>n. On each orbit its image is C_p.
# The union of the m kernels has size at most m|P|/p < |P|, so some
# automorphism rotates all m orbits. Enumerate in these coordinates.

def rot(x, j, p):
    j %= p
    return ((x << j) | (x >> (p-j))) & ((1 << p)-1)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def symmetric(p, steps):
    return sum(1 << x for x in {z % p for d in steps for z in (d,-d)})

def signature(A):
    # Positive common-neighbor count on every H-nonedge is necessary
    # unless H is a disjoint union of equal cliques (always circulant).
    n = len(A)
    mu = {(A[i]&A[j]).bit_count() for i in range(n) for j in range(i)
          if not A[i] >> j & 1}
    if len(mu) != 1 or 0 in mu:
        return None
    profiles = {tuple(sorted((A[i]&A[j]).bit_count() for j in bits(A[i])))
                for i in range(n)}
    if len(profiles) != 1:
        return None
    return (A[0].bit_count(), next(iter(mu)), next(iter(profiles)))

def graph(A):
    h = nx.Graph()
    h.add_nodes_from(range(len(A)))
    h.add_edges_from((i,j) for i,a in enumerate(A) for j in bits(a) if i<j)
    return h

def marked(h, e):
    h = h.copy()
    nx.set_node_attributes(h, {i:int(i in e) for i in h}, "end")
    return h

def edge_test(h, p):
    # One representative per orbit of the known simultaneous rotation
    # on unordered H-nonedges; marking the endpoint set permits reversal.
    roots = ([(0,j) for j in range(1,(p+1)//2)] +
             [(p,p+j) for j in range(1,(p+1)//2)] +
             [(0,p+j) for j in range(p)])
    roots = [e for e in roots if not h.has_edge(*e)]
    ref = marked(h, roots[0])
    return all(nx.is_isomorphic(ref, marked(h,e),
               node_match=lambda x,y:x["end"]==y["end"]) for e in roots[1:])

for p in (11,13):
    n = 2*p
    circs = defaultdict(list)
    for t in range(8):
        for steps in combinations(range(1,p+1),t):
            mask = symmetric(n,steps)
            if mask.bit_count()>7:
                continue
            A = [rot(mask,i,n) for i in range(n)]
            sig = signature(A)
            if sig is not None:
                h = graph(A)
                if not any(nx.is_isomorphic(h,g) for g in circs[sig]):
                    circs[sig].append(h)

    cnt = Counter()
    classes = defaultdict(list)
    for w in range(1,8):
        cross = []
        for inds in combinations(range(p),w):
            x = sum(1 << i for i in inds)
            if x == min(rot(x,j,p) for j in range(p)):
                cross.append((x,sum(1 << (-i % p) for i in inds)))
        for t in range((7-w)//2+1):
            ds = [symmetric(p,s) for s in combinations(range(1,(p+1)//2),t)]
            for a,b in combinations_with_replacement(ds,2):
                for x,y in cross:
                    cnt["rotation_normalized"] += 1
                    A = [rot(a,i,p) | rot(x,i,p)<<p for i in range(p)] + [
                         rot(y,i,p) | rot(b,i,p)<<p for i in range(p)]
                    # The cross-layer valency w is independent of the layer,
                    # so regularity requires the same t on both layers.
                    local_mu = {(A[i]&A[j]).bit_count() for i in (0,p)
                                for j in range(n) if i!=j and not A[i]>>j&1}
                    if len(local_mu)!=1 or 0 in local_mu:
                        continue
                    sig = signature(A)
                    if sig is None:
                        continue
                    cnt["passed_local_invariants"] += 1
                    h = graph(A)
                    if any(nx.is_isomorphic(h,g) for g in classes[sig]):
                        continue
                    classes[sig].append(h)
                    if any(nx.is_isomorphic(h,g) for g in circs[sig]):
                        cnt["distinct_circulant_after_invariants"] += 1
                    elif not edge_test(h,p):
                        cnt["distinct_noncirculant_not_edge_transitive"] += 1
                    else:
                        cnt["distinct_noncirculant_edge_transitive"] += 1
                        print("MATCHING TEST NEEDED:", n, "G degree", n-1-sig[0],
                              "H graph6", nx.to_graph6_bytes(h,header=False).strip().decode())
    print(n, dict(cnt), "noncirculant edge-transitive candidates",
          cnt["distinct_noncirculant_edge_transitive"], flush=True)

# Determine the exact work bound for the four 5-cycles at order 20.
# Within each layer the four possibilities have degrees 0,2,2,4.
# On any spanning forest of the nonconstant cross-layer masks, independent
# coordinate shifts permit fixing each mask to its least cyclic rotation.
cost = Counter()
ij = list(combinations(range(4),2))
for types in combinations_with_replacement(range(4),4):
    D = [[0,2,2,4][s] for s in types]
    for d in range(max(D),8):
        for a in range(6):
            for b in range(6):
                c = d-D[0]-a-b
                r,s,t = d-D[1]-a,d-D[2]-b,d-D[3]-c
                if (r+s-t)%2:
                    continue
                f = (r+s-t)//2
                ws = (a,b,c,f,r-f,s-f)
                if min(ws)<0 or max(ws)>5:
                    continue
                parent = list(range(4))
                def root(i):
                    while parent[i]!=i:
                        i=parent[i]
                    return i
                ways = 1
                for (i,j),w in zip(ij,ws):
                    v = comb(5,w)
                    if 0<w<5 and root(i)!=root(j):
                        parent[root(i)] = root(j)
                        v //= 5
                    ways *= v
                cost[d] += ways
print("Order 20: exact normalized generator sizes by complement degree",
      sorted(cost.items()), "total", sum(cost.values()))
```

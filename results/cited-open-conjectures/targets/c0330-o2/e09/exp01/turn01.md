```python
from fractions import Fraction
from itertools import combinations, permutations
from math import comb
import networkx as nx

m, Delta = 13, 9

def max_edges_without_high_pair(j, h):
    # Choose the rows and columns allowed degree >= h. No edge may join them.
    best = 0
    for nr in range(j + 1):
        for nc in range(j + 1):
            D = nx.DiGraph()
            for i in range(j):
                D.add_edge("s", i, capacity=j if i < nr else h - 1)
                D.add_edge(j + i, "t", capacity=j if i < nc else h - 1)
                for b in range(j):
                    if i >= nr or b >= nc:
                        D.add_edge(i, j + b, capacity=1)
            best = max(best, nx.maximum_flow_value(D, "s", "t"))
    return best

def profiles(r, j, allowed):
    # Counts of a third omission in C,A,B,T; the repaired A,B endpoints stay.
    # No upper bound on |T| is needed, so this covers every s.
    for c in range(r - j + 1):
        for a in range(j):
            for b in range(j):
                t = r - c - a - b
                if t >= 0 and {r-c-a, r-c-b} <= allowed:
                    yield c, a, b, t

def tight_core_types(k, j):
    # Positions of complement(P_k) lying in the independent T.
    # All other positions lie in one block and already see the opposite block.
    V = set(range(k))
    deg = [sum(abs(i-b) > 1 for b in V) for i in V]
    for h in range(k + 1):
        for T in combinations(range(k), h):
            B = V.difference(T)
            if (len(B) <= j and all(abs(i-b) <= 1 for i,b in combinations(T, 2))
                    and all(deg[i] + j <= Delta for i in B)):
                yield T, [deg[i] for i in B]

def repaired_block_fits(x, y, k):
    # Exact embedding test for the nonisolates of K_{x,y} minus the repaired edge.
    edges = [(i, x+b) for i in range(x) for b in range(y) if (i,b) != (0,0)]
    V = sorted({v for e in edges for v in e})
    if len(V) > k:
        return False
    for slots in permutations(range(k), len(V)):
        f = dict(zip(V, slots))
        if all(abs(f[u]-f[v]) > 1 for u,v in edges):
            return True
    return False

avoid = {j: max_edges_without_high_pair(j, 7) for j in (7, 8)}
print("Exact cross-edge maxima without a degree-7/degree-7 edge:", avoid)

for k in (5, 6):
    r = m - k
    p = (5*m - 4 + 5)//6 if k == 5 else m - m//10
    need = comb(m, 2) - p + 1
    Q = comb(k, 2) - k + 2
    cap = [Delta*(r-j) + j*j + 2*Q for j in range(r+1)]
    allowed = {j for j in range(r+1) if cap[j] >= need}
    print(f"\nk={k}: p={p}, need={need}, Q={Q}, overlap caps={cap}")

    for j in sorted(allowed & {7, 8}):
        holes = cap[j] - need
        assert j*j - holes > avoid[j]
        omit = 7 - 1 - (k-2)
        surviving = [q for q in profiles(r, j, allowed) if min(q[1:3]) >= omit]
        print("long distance, hole budget, minimum omitted per side, profiles:",
              j, holes, omit, surviving)
        assert not surviving
    allowed -= {7, 8}

    for j in ([6] if k == 5 else [3, 6]):
        assert cap[j] == need  # full cross block, independent T, two tight cores
        types = list(tight_core_types(k, j))
        print("tight distance, possible labeled T-subsets of the path:", j, len(types))
        if types:
            assert (k, j) == (5, 6)
            # Upper bound on block vertices complete to the original C.
            csize = r - j
            can_see_C = max(j - sum(d+j+csize > Delta for d in ds) for _,ds in types)
            viable = [q for q in profiles(r, j, allowed)
                      if repaired_block_fits(j-q[1], j-q[2], k)]
            print("max C-complete per block:", can_see_C, "cross-repair profiles:", viable)
            remaining = []
            for c,a,b,t in viable:
                # A new distance-six pair forces its difference blocks complete.
                forces_B = r-c-a == 6 and c == 0 and b > can_see_C
                forces_A = r-c-b == 6 and c == 0 and a > can_see_C
                if not (forces_A or forces_B):
                    remaining.append((c,a,b,t))
            print("profiles after enforcing new tight pair:", remaining)
            assert not remaining
        allowed.remove(j)

    d = max(allowed)
    # Twice the anchor charge per vertex: 2*out + internal degree.
    charges = [2*out+i for i in range(r) for out in range(Delta+1)
               if i+out <= Delta and out <= k-2+d+(i == 0)]
    bound = Q + Fraction(r*max(charges), 2)
    print("remaining distances:", sorted(allowed), "anchor bound:", bound,
          "integer bound:", int(bound), "strict improvement needs:", need)
    assert bound < need
```

```python
from functools import cache
from math import isqrt
from collections import Counter
import networkx as nx

# Extend the rank range without enumerating isomorphism classes that
# the leaf screens exclude wholesale. All bounds below use integers.
Q = 10**10
@cache
def Bup(d):
    return (d+2)*Q//2 - isqrt(2*d*Q*Q)

@cache
def xlo(d):
    # Q times a lower bound for x_d = 1/sqrt(2) - 1/sqrt(d).
    return isqrt(Q*Q//2) - isqrt(Q*Q//d) - 1

@cache
def packed(E, cap):
    # g(e) = 1+(e+2)/2-sqrt(2*(e+2)) is convex, g(0)=0.
    # Packing excess into parts as large as possible maximizes sum g.
    q, s = divmod(E, cap)
    return q*Bup(cap+2) + (Bup(s+2) if s else 0)

def frontier(k):
    E = 2*k-2
    delta_only = None
    combined = None
    for D in range(3, E+3):
        cap = D-2
        if packed(E, cap) <= D*Q:
            continue
        q, s = divmod(E, cap)
        ds = (D,)*q + ((s+2,) if s else ())
        if sum(Bup(d)-1 for d in ds) > D*Q:
            delta_only = ds
        else:
            raise ArithmeticError("unresolved packed bound")

        # If h core edges are direct, at least k-h subdivided corridors
        # are outside any core spanning tree; each supplies a distinct leaf.
        # Also S = B - sum_direct 2*x_d*x_e. The leaf lower bound is
        # max(D,k-h). It suffices to lower-bound the cost of H=max(0,k-D)
        # disjoint stub pairs: if h<H, add H-h arbitrary virtual pairs,
        # each costing <1; if h>H, discard h-H of the direct pairs.
        H = max(0, k-D)
        target = D*Q*Q + 2*H*xlo(3)**2

        def search(rem, last, prefix, ub):
            if (ub + packed(rem, last))*Q <= target:
                return None
            if rem:
                for e in range(min(rem, last), 0, -1):
                    hit = search(rem-e, e, prefix+(e+2,), ub+Bup(e+2))
                    if hit is not None:
                        return hit
                return None
            # Relax incidence constraints. Select the 2H smallest stubs
            # and pair extremes (rearrangement inequality).
            stubs = [xlo(d) for d in reversed(prefix) for _ in range(d)][:2*H]
            assert len(stubs) == 2*H
            cl = sum(2*stubs[i]*stubs[-1-i] for i in range(H))
            if ub*Q-cl <= D*Q*Q:
                return None
            # xlo(d)+3 is a strict upper enclosure in the same units.
            cu = sum(2*(stubs[i]+3)*(stubs[-1-i]+3) for i in range(H))
            assert (ub-len(prefix))*Q-cu > D*Q*Q
            return tuple(sorted(Counter(prefix).items())), H

        combined = search(E-cap, cap, (D,), Bup(D))
        if combined is not None:
            break
    return delta_only, combined

first_delta = None
for k in range(2, 46):
    d, both = frontier(k)
    if d is not None and first_delta is None:
        first_delta = k
        print("first rank not wholly excluded by S<=Delta:", k,
              "an excess-packing witness:", sorted(Counter(d).items()), flush=True)
    if both is not None:
        print("first profile not excluded even by relaxed direct-pair/leaf screen:",
              "rank", k, "(degree,count), H:", both, flush=True)
        break
    last_complete = k
print("complete leafless rank interval by combined screen: 2 through", last_complete)

# Explicit graph at the first Delta-only frontier. Replace two edges
# of a 5-regular circulant and subdivide every remaining edge once.
G = nx.circulant_graph(16, [1, 2, 8])
G.remove_edges_from([(0, 2), (0, 14)])
G.add_edge(2, 14)
A = nx.Graph()
for i, (u, v) in enumerate(sorted(tuple(sorted(e)) for e in G.edges()), 16):
    A.add_edges_from([(u, i), (i, v)])
ecc = nx.eccentricity(A)
print("circulant example: n,m,rank =", len(A), A.number_of_edges(),
      A.number_of_edges()-len(A)+1, "eccentricity histogram =", sorted(Counter(ecc.values()).items()),
      "R degree-pair histogram =", sorted(Counter(tuple(sorted((A.degree(u), A.degree(v))))
                                                    for u, v in A.edges()).items()))
```

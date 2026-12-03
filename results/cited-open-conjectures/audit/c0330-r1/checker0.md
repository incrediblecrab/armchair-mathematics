```python
from itertools import combinations, permutations, product
from math import comb


def a(k):
    if 3 <= k <= 5:
        return k
    if k < 3:
        raise ValueError("a_k is defined only for k >= 3")
    t = k // 2
    return 3 * 2**(t - 1) - 2 if k % 2 == 0 else 2**(t + 1) - 2


# A graph is a finite vertex tuple and a frozenset of undirected edges (u, v), u < v.
def simple(G):
    V, E = G
    return len(V) == len(set(V)) and all(u in V and v in V and u < v for u, v in E)


def contains_copy(G, H):
    V, E = G
    W, F = H
    if len(W) > len(V) or len(F) > len(E):
        return False
    for image in permutations(V, len(W)):
        f = dict(zip(W, image))
        if all(tuple(sorted((f[u], f[v]))) in E for u, v in F):
            return True  # Nonedges of H impose no condition.
    return False


def certify_zero_minimum(label, G, H, required_order):
    V, E = G
    valid = simple(G) and simple(H) and len(V) == required_order
    free = not contains_copy(G, H)

    # The quoted quantifier ranges over E(G), not over missing edges.
    successes = sum(contains_copy((V, E | {e}), H) for e in E)
    saturated = free and successes == len(E)

    print(f"{label}: target order={len(H[0])}, target size={len(H[1])}; "
          f"host order={len(V)}, required order={required_order}, host size={len(E)}")
    print(f"  simple finite undirected graphs and correct order={valid}; "
          f"target-free={free}; additions containing target={successes} of {len(E)}; "
          f"saturated={saturated}")
    if valid and saturated and len(E) == 0:
        return 0  # Attains the universal lower bound on the number of edges.
    return None


def vertices(count):
    return tuple(range(1, count + 1))


def path_edges(V):
    return frozenset(zip(V, V[1:]))


k, s, n = 3, 3, 6
ak = a(k)
hypotheses = k >= 3 and s >= 3 and n >= ak + s
print(f"k={k}, s={s}, n={n}, a_k={ak}, a_k+s={ak + s}; "
      f"k>=3: {k >= 3}, s>=3: {s >= 3}, n>=a_k+s: {n >= ak + s}")

C = vertices(s)
Q = tuple(range(s + 1, s + k + 1))
join = (C + Q, frozenset(combinations(C, 2)) | path_edges(Q) | frozenset(product(C, Q)))
path = (vertices(k), path_edges(vertices(k)))

lhs = certify_zero_minimum("K_s join P_k", (vertices(n), frozenset()), join, n)
tail = certify_zero_minimum("P_k", (vertices(n - s), frozenset()), path, n - s)

if not hypotheses:
    print("VERDICT: DOES-NOT-REFUTE")
elif lhs is None or tail is None:
    print("Reason: the supplied graphs did not certify both minima.")
    print("VERDICT: UNDECIDED")
else:
    clique_term, cross_term = comb(s, 2), s * (n - s)
    rhs = clique_term + cross_term + tail
    print(f"sat(n,K_s join P_k)={lhs}; sat(n-s,P_k)={tail}; "
          f"RHS={clique_term}+{cross_term}+{tail}={rhs}")
    print("VERDICT: REFUTES" if lhs != rhs else "VERDICT: DOES-NOT-REFUTE")
```

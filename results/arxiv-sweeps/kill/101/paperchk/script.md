```python
# arXiv:2611.08244v1, immediately following (1.1):
# "Akbari et al. [2] conjectured that, in fact, m(r) = n(r)."
#
# Section 1:
# "Let G be a graph with vertex set V (G) = {v1 , v2 , . . . , vn }, and edge set
# E(G) = {(vi , vj ) : vi ∼ vj },
# where the notation vi ∼ vj indicates that the vertices vi and vj are adjacent in G, i.e.,
# there is an edge between vi and vj . The order and size of the graph G are |V (G)| and
# |E(G)|, respectively."
#
# "For a graph G, the adjacency matrix is a square matrix of order n such that the (i, j)
# entry of A(G) is 1 if the vertices vi and vj are adjacent and 0 otherwise, with respect
# to an arbitrary labeling of the vertices of G. We often denote A(G) simply by A. The
# nullity n(G) and rank r(G) of a graph G are the nullity and rank of the associated
# matrix A(G), respectively."
#
# "A graph is said to be reduced if no two vertices have the same
# set of neighbours. Let m(r) denote the maximum possible order of a reduced graph of
# rank r."
#
# Equation (1.1), with exponents transcribed using ^:
# "Moreover, for every r ≥ 2, they constructed a
# graph of rank r and order n(r), where
#          ⎧ 2^((r+2)/2) − 2,     r is even
#   n(r) = ⎨                                    (1.1)
#          ⎩ 5·2^((r−3)/2) − 2,   r is odd."
#
# Section 2:
# "Let Mn (R) be set of all real square matrices of order n. For A ∈ Mn (R), we denote by
# N (A), the null space of A and use R(A), to denote the range space of A. The dimension
# of the subspace R(A) is called the rank of A and is denoted by r(A)."
#
# "Let G be a graph with vertex set V (G). For a vertex v ∈ V (G), we denote N (v) as the
# set of vertices that are adjacent to vertex v in G, usually called the Neighbourhood of
# v in G."
#
# "Throughout this paper, we restrict to simple graphs, which are graphs with no multiple
# edges or loops."

import json

STATEMENT = "Akbari et al. [2] conjectured that, in fact, m(r) = n(r)."
WITNESS = '{"r": 2, "vertices": [1, 2, 3], "edges": [[1, 2]]}'


def real_rank(a):
    """Put the square integer matrix in echelon form and count its pivots."""
    n = len(a)
    rank = 0
    for col in range(n):
        p = next((i for i in range(rank, n) if a[i][col]), None)
        if p is None:
            continue
        a[rank], a[p] = a[p], a[rank]
        pivot = a[rank]
        for i in range(rank + 1, n):
            row = a[i]
            if row[col]:
                # Scaling by a nonzero pivot and subtracting a multiple of
                # another row preserves real rank without requiring division.
                a[i] = [pivot[col] * x - row[col] * y for x, y in zip(row, pivot)]
        rank += 1
    return rank


def decide(witness):
    r = witness["r"]
    if type(r) is not int or r < 2:
        return False, "The claimed rank is not an integer in the domain of (1.1)."

    vertices = witness["vertices"]
    order = len(vertices)
    neighbours = {v: set() for v in vertices}
    if len(neighbours) != order:
        return False, "The vertex list repeats a label."

    for edge in witness["edges"]:
        if len(edge) != 2 or any(v not in neighbours for v in edge):
            return False, "An edge is not a pair of vertices from the vertex set."
        u, v = edge
        if u == v or v in neighbours[u]:
            return False, "The witness contains a loop or a repeated undirected edge."
        neighbours[u].add(v)
        neighbours[v].add(u)

    distinct = {frozenset(s) for s in neighbours.values()}
    if len(distinct) != order:
        return False, "Two vertices have the same set of neighbours, so the graph is not reduced."

    rank = real_rank([[int(v in neighbours[u]) for v in vertices] for u in vertices])
    if rank != r:
        return False, f"The adjacency matrix has rank {rank}, not the claimed rank {r}."

    if r % 2 == 0:
        predicted = 2 ** ((r + 2) // 2) - 2
    else:
        predicted = 5 * 2 ** ((r - 3) // 2) - 2

    if order <= predicted:
        return False, f"Order {order} does not force the maximum m({r}) above n({r}) = {predicted}."

    note = " (including the empty set)" if frozenset() in distinct else ""
    return True, (
        f"The simple graph has {order} distinct neighbourhoods{note} and adjacency rank {rank}. "
        f"Thus m({r}) >= {order} > {predicted} = n({r})."
    )


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": STATEMENT, "reason": reason}))
```

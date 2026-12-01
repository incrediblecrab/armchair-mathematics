```python
# Question 9.3. Do normal complexes with fd(∆) = 1 satisfy the Hirsch bound? By Main
# Theorem B and Proposition 8.3, the maximum of diam(∆) over normal 3-dimensional
# complexes with fd = 1 on n vertices lies between n − 7 (for n ≥ 14) and 2(n − 4).
#
# Section 3, Notation:
# Throughout, ∆ is a (finite) pure simplicial complex of dimension d − 1 on
# a vertex set V with |V | = n. The dual graph G(∆) has the facets of ∆ as nodes, and its
# edges join facets that are adjacent, i.e. that share exactly d − 1 vertices; diam(∆) is its
# diameter. The link of a face σ is lk∆ (σ) = {τ : τ ∩ σ = ∅, τ ∪ σ ∈ ∆}.
#
# A minimal nonface is a set M ⊆ V with M ∉ ∆ but all proper subsets in
# ∆; V is always the vertex set of ∆, so minimal nonfaces have at least two elements.
#
# Section 1:
# The question is typically asked for normal complexes, i.e. complexes ∆ where for every
# face σ, including the empty one, the facets containing σ induce a connected subgraph of
# G(∆).
#
# In 2014, Adiprasito–Benedetti [AB14] showed that if a (d − 1)-dimensional simplicial
# complex ∆ is normal and flag (i.e. if every minimal nonface has two elements), then
# diam(∆) ≤ n − d.
#
# Let us call ∆ k-locally flag if lk∆ (σ) is flag for every face σ with |σ| ≥ k. Thus
# 0-locally flag means flag, and 1-locally flag (or simply “locally flag”) means that all vertex
# links are flag. Note that every k-locally flag complex is also (k + 1)-locally flag. The flag
# deficiency of ∆ is
#    fd(∆) := min{k : ∆ is k-locally flag} = 1 + max{|σ| : σ ∈ ∆, lk∆ (σ) is not flag},
# where by convention max ∅ := −1.
#
# Remark 5.5: “the Hirsch bound diam(∆) ≤ n − d.”

import json
from collections import deque
from itertools import combinations

QUESTION = "Question 9.3. Do normal complexes with fd(∆) = 1 satisfy the Hirsch bound?"

WITNESS = """{
  "n": 7, "d": 3,
  "facets": [[0,1,2], [1,2,3], [0,3,4], [0,2,5], [1,4,5],
             [3,4,5], [0,3,6], [1,3,6], [0,5,6], [1,5,6]],
  "endpoints": [[0,1,2], [3,4,5]], "distance": 5
}"""


def distances(graph, start, allowed):
    dist = {start: 0}
    queue = deque([start])
    while queue:
        facet = queue.popleft()
        for other in graph[facet] & allowed:
            if other not in dist:
                dist[other] = dist[facet] + 1
                queue.append(other)
    return dist


def large_minimal_nonface(faces):
    vertices = sorted(frozenset().union(*faces))
    for size in range(3, len(vertices) + 1):
        for candidate in combinations(vertices, size):
            m = frozenset(candidate)
            # Downward closure makes it sufficient to check one-vertex deletions.
            if m not in faces and all(m - {v} in faces for v in m):
                return candidate
    return None


def decide(witness):
    facets = set(map(frozenset, witness["facets"]))
    n = len(frozenset().union(*facets))
    ranks = {len(f) for f in facets}
    if n != witness["n"] or ranks != {witness["d"]}:
        return False, "The facets do not give a pure complex of the stated dimension and vertex count."
    d = ranks.pop()

    faces = {
        frozenset(s)
        for f in facets
        for size in range(d + 1)
        for s in combinations(f, size)
    }
    graph = {f: set() for f in facets}
    for f, g in combinations(facets, 2):
        if len(f & g) == d - 1:
            graph[f].add(g)
            graph[g].add(f)

    obstructions = {}
    for sigma in faces:
        containing = {f for f in facets if sigma <= f}
        reached = distances(graph, next(iter(containing)), containing)
        if len(reached) != len(containing):
            return False, f"The facets containing face {sorted(sigma)} induce a disconnected graph."

        link = {s - sigma for s in faces if sigma <= s}
        missing = large_minimal_nonface(link)
        if missing is not None:
            obstructions[sigma] = missing

    fd = 1 + max(map(len, obstructions), default=-1)
    if fd != 1:
        return False, f"The complex is normal, but its flag deficiency is {fd}, not 1."

    rows = {f: distances(graph, f, facets) for f in facets}
    diameter = max(max(row.values()) for row in rows.values())
    a, b = map(frozenset, witness["endpoints"])
    missing = list(obstructions[frozenset()])
    reason = (
        f"The complex is normal; {missing} is a minimal nonface, but every nonempty "
        f"face has a flag link, so fd = {fd}. "
        f"The listed endpoints have distance {rows[a][b]} (claimed {witness['distance']}); "
        f"the diameter is {diameter} and the Hirsch bound is {n} − {d} = {n - d}."
    )
    return diameter > n - d, reason


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": QUESTION, "reason": reason},
                     ensure_ascii=False))
```

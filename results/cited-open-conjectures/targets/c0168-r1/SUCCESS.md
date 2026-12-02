Verifier confirmed a counterexample.

CONSTRUCTION:
Take vertices z and (i,j) for i∈{1,2}, j∈{1,…,16}. For each i, join every pair of distinct vertices with first coordinate i except the pair {(i,1),(i,2)}. Add the edges {z,(1,1)} and {z,(2,1)}. Add no other edges.

VERIFIER:
VERDICT:
{"refutes":true,"reason":"The connected 33-vertex graph has λ₂ ≥ 119/8 and μ₁ < 67/4. Hence λ₂ − (μ₁ − 2) > 1/8, refuting Conjecture 2.","certificate":"Take two disjoint copies of K₁₆, delete edge {1,2} in each, and add a vertex z adjacent only to vertex 1 of each copy. Let U have the two copy indicators as columns. From the adjacency matrix A, UᵀU = 16I₂ and UᵀAU = 238I₂, so every nonzero vector in their span has Rayleigh quotient 119/8. Courant–Fischer gives λ₂ ≥ 119/8. For L = diag(A·1) − A, exact computation gives det(tI + 67I − 4L) = (t+3)^26(t+67)(t^3+69t^2+579t+247)(t^3+77t^2+691t+511). Every factor is positive for t ≥ 0. Since 4μ₁ − 67 is a root, it is negative."}


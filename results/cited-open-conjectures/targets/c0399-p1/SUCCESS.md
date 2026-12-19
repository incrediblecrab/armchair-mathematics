Verifier confirmed a counterexample.

CONSTRUCTION:
Five mutable vertices, no frozen vertices. In vertex order (b,w,c,u,v), use black vertices b,c and white vertices w,u,v. Γ has no edges (5A₁, hΓ=2); the only arrows are b→w, c→u, c→v, all in Δ. Start at (2,1,1,1,2). Each round mutate b,c first, then w,u,v using the updated black labels. At each mutation let s be the sum of current Δ-neighbor labels and replace xₖ by max(0,s)−xₖ. Red means s<0, blue means s>0.

VERIFIER:
VERDICT:
{"refutes":true,"reason":"The construction refutes Conjecture 1.2 as stated under §2.2: the least joint period has 54 red mutations, not 10. It does not refute a version restricted to connected quivers or to a single pair of connected Dynkin diagrams. The discrepancy comes from repeating each component’s cycle to reach a common period.","certificate":"Take the five mutable vertices (b,w,c,u,v), arrows b→w, c→u, c→v in Δ, and initial labels (2,1,1,1,2). All black vertices are sources and all white vertices are sinks, so mutating either class reverses the quiver. The components are A₁⊗A₂ and A₁⊗A₃; Theorem 1.1 gives uniform periods of 5 and 6 black-then-white rounds. The Γ-sum is always zero. Iterating (2.2) on (b,w) gives Δ-sum pairs (1,−1),(−1,1),(2,1),(−1,−1),(1,2): first return at round 5, with 4 reds. On (c,u,v) the triples are (3,2,2),(1,−1,−1),(−1,1,1), repeated twice: round 3 ends at (1,2,1), and the first return to (1,1,2) is round 6. This gives 6 reds. No Δ-sum is zero, so the labeling is generic. The least joint period is lcm(5,6)=30 rounds, with 6·4+5·6=54 reds and 150−54=96 blues. Since Γ=5A₁ has common Coxeter number 2, the predicted count is 2·5=10."}


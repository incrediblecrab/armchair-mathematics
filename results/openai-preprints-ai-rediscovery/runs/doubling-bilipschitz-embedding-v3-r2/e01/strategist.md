[
  {
    "idea": "Reduce the positive direction to a uniform finite-subset theorem by compactness.",
    "why": "The finite embeddings need not agree. What must be uniform is their target dimension k and distortion D; their scale factors can be normalized separately.",
    "compute": "First prove in Lean that every finite F ⊆ S has doubling bound λ² if S has bound λ: cover twice, then recenter each radius-r/4 ball meeting F at a point of F. Next fix o ∈ S and use the compact product of closed Euclidean balls B̄(0, D·dist(x,o)), indexed by x ∈ S. Each normalized pairwise embedding constraint is closed. Any finite list of constraints is satisfied by embedding its endpoints together with o, translating o to zero, and assigning zero elsewhere.",
    "progress_signal": "A finite-witness lemma: if S fails to embed at fixed k,D, some finite F ⊆ S already fails at those same parameters and has doubling bound at most λ². Thus bounds k(λ),D(λ) for finite sets would suffice for answer_P."
  },
  {
    "idea": "Test a negative construction in which each refinement introduces new orthogonal loops, using the induced Hilbert distance rather than graph distance.",
    "why": "Independent loop directions increase isometric dimension. The test is whether they also force dimension growth at fixed distortion without increasing the doubling bound.",
    "compute": "Start with a unit segment. At round j ≥ 1, replace each edge [p,q] by two paths p–a–(m ± 4⁻ʲe)–b–q, where a,m,b are its quarter, middle and three-quarter points and e is fresh for that edge. Squared distances are rational. At depths one and two, compute centered covering numbers by finite set cover at the thresholds r = d(u,v) and r = 2d(u,v) and between them. On small subconfigurations test for a positive semidefinite Gram matrix G of rank ≤ k satisfying dᵢⱼ² ≤ Gᵢᵢ + Gⱼⱼ − 2Gᵢⱼ ≤ D²dᵢⱼ².",
    "progress_signal": "An exact calibration: the first middle square rejects k=1,D=2, since four ordered line images must span at least three side lengths after normalization, but may span at most 2√2. At later depths seek certificates excluding larger k; a disproof needs a uniform covering bound and obstructions for every fixed k,D, not merely growing isometric rank."
  },
  {
    "idea": "Prove a constructive gluing lemma that reuses Euclidean coordinates across dyadic annuli.",
    "why": "This isolates a geometric obstacle: incompatible orientations at widely separated radii cannot alone cause failure if the annuli have uniform embeddings.",
    "compute": "Fix o and write ρ(x)=dist(x,o). On each annulus [2^(j−1),2^(j+3)] in ρ, normalize a k-dimensional chart to lower constant 1 and upper constant D, and translate one chart value to zero. Multiply by a piecewise-linear radial cutoff equal to one on [2^j,2^(j+2)] and zero at the outer endpoints. Extend by zero. Put charts with the same j modulo 4 in one coordinate block and append ρ as one coordinate.",
    "progress_signal": "First verify that each cutoff chart is 33D-Lipschitz, using chart diameter ≤ 2^(j+4)D. Same-block supports are disjoint. Two positive radii within a factor of two share a cutoff-one chart; otherwise the radial coordinate separates the points by at least dist(x,y)/3, including when one radius is zero. This yields a checkable embedding lemma with target dimension 4k+1."
  }
]

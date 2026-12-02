[
  {
    "idea": "Look for a two-dimensional hive with exactly three lattice points, one in its relative interior.",
    "why": "This predicts a failure at a specific scale. If F(M) is the stretched LR coefficient and I counts relative-interior lattice points, Ehrhart reciprocity gives F(-1)=I. Since F is quadratic with F(0)=1 and F(1)=3, it follows that F(2)=6+I.",
    "compute": "Enumerate five-part triples where the equal-part block lengths of each of λ and μ are a permutation of (2,1,1,1), and those of ν are a permutation of (2,2,1). These flag types have expected quotient dimension two. Use adjacent block gaps 1 through 3, set λ₅=μ₅=0, and determine ν₅ by size. Count LR tableaux at M=1, then at M=2 only for survivors with count three. Check actual hive dimension by exact rhombus inequalities rather than assuming it.",
    "progress_signal": "A triple with F(1)=3 and F(2)≥7 is a certificate. Conversely, for every verified two-dimensional survivor, F(2)=6 proves the quadratic branch at every scale."
  },
  {
    "idea": "Search nonrectangular Kostka coefficients whose stretching degree is already known to exceed two.",
    "why": "Take an n-part shape ρ with three distinct part values of multiplicities n−2, 1, 1 in any order. For sorted content a strictly dominated at every proper prefix, the fixed-content Gelfand–Tsetlin polytope has dimension d=(2n−3)−(n−1)=n−2. Thus for n≥5, finding K(ρ,a)=3 would force a failure, even if doubling looks normal.",
    "compute": "Use n=5,6,7, smallest part zero, and both gaps between distinct values from 1 through 4. Enumerate sorted contents of the correct size satisfying the strict prefix inequalities. Count by horizontal-strip recursion, capping at four only during screening. Convert each hit to an explicit LR triple by λᵢ=Σⱼ₍ⱼₔᵢ₎aⱼ (the sum over j>i), νᵢ=λᵢ+aᵢ, μ=ρ. The skew rows occupy disjoint columns at every stretch, so the LR coefficient is exactly K(Mρ,Ma).",
    "progress_signal": "For a base count of three, compute exact counts for M=2 through 2d−2 until one misses both predictions. This range suffices: each difference polynomial already has roots at 0 and 1 and has at most d−2 further roots."
  },
  {
    "idea": "Transpose certified low-rank triples to obtain high-rank candidates without having to search high rank for base multiplicity three.",
    "why": "Simultaneous conjugation preserves the base LR coefficient, but it does not commute with horizontal stretching. Doubling a transposed partition corresponds, after transposing back, to repeating each original row twice—not to doubling its length.",
    "compute": "For r=4,5, take λᵣ=μᵣ=0 and successive gaps of λ and μ in {1,2}. Expand each Schur product through r rows; keep outputs ν with coefficient three, connected ν/λ, and ν₁≥8. For each transposed triple compute M=2,3,4 in batches. Equivalently, count LR tableaux after repeating every part of each original partition M times. Recount any hit directly on the horizontally stretched transposed triple.",
    "progress_signal": "Record the transposed triple and an exact count outside {5,6}, {7,10}, or {9,15} at M=2, 3, or 4 respectively. Merely taking a different allowed branch from the untransposed triple is not a counterexample."
  }
]

[
  {
    "idea": "Search duals of simple rank-3 matroids on 8–11 points by line-size histogram. This tests ranks 5–8 without enumerating matroid isomorphism classes.",
    "why": "Relative to the uniform dual, a subset can change rank or flat status only if its complement contains at least three points of one line and at most one point outside it. Nested affected complements must use the same line: otherwise two distinct lines share at least two points. Thus each change in a flag count is attributable to a single line, and Theorem 4.9 makes the gamma polynomial additive in these changes.",
    "compute": "For each n, compute G₀ = Γ((U₃,ₙ)*) and Gₛ for the dual of the rank-3 matroid with one s-point line and all other lines of size two, using the flat recurrence. For a histogram mₛ, test G₀ + Σₛ mₛ(Gₛ−G₀). Enumerate nonnegative histograms with 3 ≤ s < n and Σₛ mₛ binom(s,2) ≤ binom(n,2). Only for a negative quadratic or cubic discriminant, backtrack for actual line subsets of the prescribed sizes meeting pairwise in at most one point.",
    "progress_signal": "A negative discriminant for a histogram is not a counterexample until its lines are realized. The line list then specifies the matroid: all uncovered pairs are two-point lines. Recompute H* directly on its dual. If no realizable histogram fails, that excludes this entire subclass in the stated range."
  },
  {
    "idea": "Test rank-7 transversal matroids with four classes competing for overlapping sets of slots: N₁={1,2}, N₂={2,3,4}, N₃={1,4,5}, N₄={3,5,6,7}.",
    "why": "Increasing a class size changes the number of flags through it without increasing its rank. The overlaps are unequal: classes 1 and 4 use disjoint slots, whereas classes 2 and 3 each compete with both. Varying their sizes independently tests whether these different upper intervals can drive two gamma roots together.",
    "compute": "Give class i exactly mᵢ=|Nᵢ|+uᵢ elements, with uᵢ independently in {0,3,31}: 81 cases. For a count vector a, the matching rank is min over J⊆{1,2,3,4} of |⋃ᵢ∈J Nᵢ| + Σᵢ∉J aᵢ. A flat has aᵢ<|Nᵢ| or aᵢ=mᵢ, so at most 240 types need testing. Retain types where every available one-element addition raises rank. In the flat recurrence, weight each upper type b≥a by ∏ᵢ binom(mᵢ−aᵢ,bᵢ−aᵢ).",
    "progress_signal": "For Γ=a+bt+ct²+dt³, compare disc(Γ)/(b²c²) across the grid. This exact ratio is unaffected by overall scaling or rescaling t. Refine class sizes around its minimum; a negative value, together with the four sizes and H*, certifies failure."
  },
  {
    "idea": "Test cographic matroids of two cycles joined by a scrambled perfect matching. On vertices uᵢ,vᵢ indexed modulo m, use both cycle rims and the edges uᵢvπ(i).",
    "why": "The cographic rank is m+1. Adjacent pairs preserved by π create four-cycles; scrambled stretches give different cycle structures. In the cographic lattice a flat is the complement of a bridgeless edge set, so this contrast changes upper intervals. Choosing nonplanar graphs keeps the test outside the graphic family in the log.",
    "compute": "Screen nonplanar representatives for m=5,6 modulo dihedral relabeling of each rim and exchange of rims. For m=7 start with the first six lexicographic representatives having both preserved and broken cyclic adjacencies. From a flat complement D, delete one edge and then all resulting bridges; the distinct outputs give its upper covers. Label each cover by the least edge removed from D in a fixed edge order. Use Theorem 4.9 to count maximal chains by number of ascents, rejecting consecutive ascents and a final ascent.",
    "progress_signal": "Compare exact gamma discriminants at fixed m, where rearranging the matching changes neither rank nor ground-set size. For any negative value, retain (m,π) and independently recompute H* by the flat recurrence using rk(F)=|F|+1−c(G−F), counting isolated vertices as components. Positive results are further evidence for the conjecture, not a proof."
  }
]

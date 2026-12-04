[
  {
    "idea": "Prove P by covering each color class with affine subspaces on which the coordinate sum retains most of its variance.",
    "why": "Let L=∑ᵢXᵢ. Give monochromatic affine cells B nonnegative weights w_B with ∑_{B∋x}w_B=1, and set p_B=w_B|B|/2ⁿ. Total variance and Cauchy–Schwarz give singletonSum(f)² ≤ (1−(Ef)²)∑_B p_B(n−Var_B L). Thus a cover of average variance deficit O(deg f) suffices. There is a concrete starting lemma: n−Var_B L is at most the maximum Hamming weight in the dual of the direction space of B. Indeed, group nonconstant coordinates equal up to sign on B. A class of size m contributes at most 2⌊m/2⌋ to the deficit, and the dual contains an even subset of that size from every class simultaneously, together with all fixed coordinates.",
    "compute": "Formalize the cell lemma and cover inequality. Then minimize the exact deficit by rational LP on singleton-aligned representatives of all degree-deficient four-bit tables, followed by selected six-bit cubics. Use the actual variance deficit as the objective: a cell with a high-weight dual word can still be cheap.",
    "progress_signal": "The lemma proves C=1 in every degree for functions admitting a monochromatic affine cover with dual weights at most deg f. The LP supplies either explicit cheaper covers suggesting a general construction, or a rational dual certificate ruling out the proposed sharp cover bound for a specific function—not ruling out P."
  },
  {
    "idea": "Construct a counterexample by iterating a ternary gate that propagates sign bias faster than it propagates polynomial degree.",
    "why": "Seed a symbol S=(X₁+X₂)/2 with law π=(1/4,1/2,1/4) on {−1,0,1}. For an odd gate T preserving π, the odd bias direction is one-dimensional and its multiplier is λ=2 E[T(S₁,…,S_b)∑ᵢSᵢ]. Track S and S² separately, assigning costs c₁,c₂. If every interpolation monomial of Tʲ has input cost ≤D cⱼ for j=1,2, disjoint iteration gives both contrasts degree O(Dᵏ). Resolve the final zero with a fresh sign Y: Sₖ+(1−Sₖ²)Y is Boolean and has singleton sum λᵏ+1/2. Thus λ>√D refutes P.",
    "compute": "For b=3,4,5 and c₂/c₁ in {1,3/2,2}, maximize λ at each monomial-cost breakpoint D. Use two binary indicators per table entry for outputs +1 and −1. Stationarity, oddness, and vanishing of every forbidden interpolation coefficient of T and T² are all linear constraints.",
    "progress_signal": "A winning table needs only rational interpolation and the strict check λ²>D before formalizing the iteration. Exact optima below threshold exclude whole ternary gate classes, rather than individual bias trajectories."
  },
  {
    "idea": "Search for a monotone counterexample through Möbius cancellation among overlapping minterms, without enumerating cube points.",
    "why": "For minterms E₁,…,E_b, group nonempty subfamilies J by their exact union U and set c_U=∑_{J:∪Eⱼ=U}(−1)^{|J|+1}. Then d=max_{c_U≠0}|U| is the exact degree, while μ(p)=∑_U c_U p^{|U|} is the winning probability and μ′(1/2) is the aligned singleton sum. Duplicating a coordinate with the same minterm incidences changes union sizes but not which Möbius coefficients vanish. This separates the search for cancellations from the search for large slope.",
    "compute": "Start with unlabeled graphs on at most six minterm labels: an edge denotes a coordinate shared by its endpoints. Allow private coordinates on any subset of labels and then duplicate one incidence type. Each candidate costs at most 63 union evaluations. Check the implementation on minterms {1,2},{2,3},{3,4}: the four-way monomial cancels, d=3, and μ′(1/2)=3/2.",
    "progress_signal": "Test the exact inequality (μ′(1/2)+|2μ(1/2)−1|)² > d+𝟙[d even]. A hit gives an explicit balanced winner by odd lifting and aligning the new bit, hence a counterexample by iteration. Keep unions distinct until after computing d: cancellation merely between different unions of equal size does not lower Fourier degree."
  }
]

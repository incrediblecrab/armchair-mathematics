[
  {
    "idea": "Apply arc pruning to every column of the inverse signed-neighbor matrix, in both the graph and its reversal.",
    "why": "This constrains a hypothetical general counterexample, not just a special family. Minimize template order, then arc count, among positive rational weighted obstructions. If Mz ≥ 0 and z has a negative coordinate, adding a positive witness up to the first nonnegative boundary point gives strictly positive gaps on a proper support. Restriction can only improve those gaps. Thus Mz ≥ 0 implies z ≥ 0, so B = M⁻¹ exists and B ≥ 0.",
    "compute": "For proper U ⊊ F(v), retain only U in row v and use weights B(1+t e_j). Compare coefficients as t grows to get 2B(U,j) ≤ B(C(U),j), where B(A,j) is the column sum on A. Repeat with Bᵀ: reversal transposes M and preserves minimality.",
    "progress_signal": "A Lean lemma giving both families of cuts. Omitting u from F(v) must yield 2B[u,j] ≥ 𝟙[j=v] + B(C(F(v)) ∖ C(F(v)∖{u}),j), hence B[u,v] ≥ 1/2 on every arc v→u."
  },
  {
    "idea": "Glue vertex-deletion duals by cancelling their exceptional columns.",
    "why": "A deletion dual extended by zero can have positive full-graph residual only at the deleted vertex. At every surviving column, the improvement is exactly the dual mass of sources that regain that second neighbor through the deleted vertex as sole intermediate.",
    "compute": "On the exceptional five-vertex template, check that deleting 1 admits y = e₀+e₃+e₄ with full residual e₁−e₂. Rotate through 1,2,3. Then test one rational LP allowing a nonnegative dual for each deletion, total mass one across all deletions, and summed full residual ≤ 0.",
    "progress_signal": "The three residuals cancel and the lifted vectors sum to (3,1,1,1,3). A reusable residual identity explains the unequal dual rather than merely verifying it. LP infeasibility rejects only this gluing restriction."
  },
  {
    "idea": "Test whether a dual can be chosen as a nonnegative mixture of directed-cycle indicators.",
    "why": "This is a cheap exact test of a general structural restriction. The exceptional five-vertex dual already decomposes into the three triangles 0→i→4→0; the cycles need not be individually dual.",
    "compute": "On each of the 81 nontrivial strong classes through order five, assign nonnegative rational arc flows, require inflow = outflow = y at every vertex, sum(y) = 1, and Mᵀy ≤ 0. Flow decomposition tests all cycle mixtures without listing cycles.",
    "progress_signal": "Either obtain checkable flows for all 81 classes or an exact infeasibility certificate identifying a template where the circulation restriction fails, not a counterexample to P."
  },
  {
    "idea": "Strengthen the two-prime-orbit result to arbitrary blow-ups, then test lifted two-layer duals on three orbits.",
    "why": "Translation averaging reduces weighted feasibility exactly to the orbit gap matrix Q. An explicit two-layer dual gives a new family result and supplies certificates to mix after deleting each layer of a three-layer template.",
    "compute": "Let x,y be cross-degrees and m the larger internal degree. If min(x,y) ≤ m, prove the smaller-cross row is entrywise nonpositive. Otherwise use Cauchy–Davenport to bound both diagonals by 2m+1−x−y and the off-diagonals by x−m and y−m, making (1,1) a dual. At p=3, compute exact offset unions for all 3^12 three-layer assignments; test lifted mixtures, then unrestricted Q whenever mixing fails.",
    "progress_signal": "The six-singleton regression case gives Q = −I₃. An unrestricted positive integer witness Qw > 0 feeds `notP_of_weighted_gap`; failure of a lifted mixture alone does not."
  },
  {
    "idea": "For three independent prime cyclic layers, use an alternating cycle to supply the off-layer second neighbor that separate sumset bounds miss.",
    "why": "With all six cross-offset sets nonempty, choose a layer i of outdegree d at most its indegree. Some partner j has |Aᵢⱼ|+|Aⱼᵢ| ≥ d. Their return sumset excludes zero, so Cauchy–Davenport already gives d−1 exact second neighbors at home.",
    "compute": "Choose shifts s and t in opposite directions between the other two layers. Asymmetry gives s+t ≠ 0, so alternating them forms one cycle of length 2p. The root's first neighborhood is a nonempty proper subset of that cycle; an edge leaving it supplies the missing exact second neighbor.",
    "progress_signal": "A Lean proof for all six-nonempty-offset templates, including the logged ZMod 3 obstruction, without assuming that two separate lower bounds have disjoint witnesses."
  },
  {
    "idea": "Count competing two-step walks jointly, including when a cross direction is absent.",
    "why": "For a root with a,b first neighbors in layers j,k, let d,f be the j→k and k→j offset counts and tⱼ,tₖ the off-layer exact-second counts. Asymmetry permits at most ab arcs between the two first-neighbor sets, giving a·tₖ+b·tⱼ ≥ ad+bf−ab.",
    "compute": "At a minimum-degree root with a ≥ b > 0 and a nonempty j→home return, suppose the home second count h is below a+b. Cauchy–Davenport bounds the two return degrees by b,a, so minimum degree gives d ≥ a and f ≥ b. Deduce tⱼ+tₖ ≥ b and h ≥ a. For uniformly one offset per ordered layer pair, the same competition prevents two target layers from both having zero exact-second count.",
    "progress_signal": "Two distinct gains: a minimum-degree case not requiring all six directions, and a maximum-layer-weight proof for arbitrary blow-ups of the uniform singleton family. For two offsets on five ZMod 5 layers, the next test is the sole deficit pattern h=3 with all four off-layer counts equal to one."
  },
  {
    "idea": "Certify every completion of a fixed set of rows using a dual supported on those rows.",
    "why": "This extracts a global certificate from the Paley example without repeating the excluded pruning attack on its bad rows. For an outside target w, let A be its predecessors in the support L and D be A together with its predecessors in L. The extended dual's column residual is at most 2y(A)−y(D), independently of rows outside L.",
    "compute": "Take L = V ∖ H in HallPaley. Using only intermediates in L, check that the source counts (first, exact second) are (2,2) at each target in L and (2,3) at each target in H.",
    "progress_signal": "The indicator of L certifies every oriented completion preserving the rows in L, and hence every blow-up of each completion. This is a sufficient reduction, not a universal proper-support claim."
  }
]

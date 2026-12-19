[
  {
    "idea": "Test the Ree–Tits octagon point action first: ²F₄(2)′ at degree 1755, then ²F₄(q) for q=2^(2m+1), m≥1.",
    "why": "This is the cheapest test in the group attaining equality. Its point stabilizer contains elements of order 5 but none of order 3; the degree-2925 line stabilizer has the reverse property. The line result therefore does not decide the point action.",
    "compute": "At q=2, sum the ambient class sizes D over the zero columns of the degree-1755 permutation character of the simple derived group itself. For q≥8, let W=W(F₄), J=⟨s₂,s₃⟩, F the Ree map, and T_w=ker(wF−I) on the odd-order coroot torus. Put B=⋃_{x∈W,v∈J}xT_v. Compute δ=(1/1152)Σ_w |T_w∖B|/|T_w| by inclusion–exclusion with rank-four Smith forms. This counts mixed elements too: once the semisimple part meets the Levi, its centralizer can conjugate the commuting unipotent part into the parabolic.",
    "progress_signal": "Return the zero-class labels, sizes, and 325D−89|G| at q=2 before doing any lattice calculations. Only a negative margin certifies a counterexample; none is established here."
  },
  {
    "idea": "Test all three Co₁ actions on nonzero Leech-lattice coset types in one class-table pass.",
    "why": "Three stored subgroup fusions suffice, with no permutation enumeration. The logged Co₂ and Co₃ results concern those groups as acting groups, not as stabilizers in Co₁.",
    "compute": "Use H=Co₂, Co₃, and 2¹¹:M₂₄, of indices 98280, 8386560, and 8292375 respectively. For each embedding fusion f:H→Co₁ on class columns, take the complement Z of Set(f) in the ambient columns and sum D=Σ_{i∈Z}|C_i|. Deduplicate the fusion image before taking its complement.",
    "progress_signal": "Three exact integer margins 325D−89|Co₁| finish the branch. For any negative margin, the stabilizer and missed ambient columns give the certificate."
  },
  {
    "idea": "Test split F₄(q) on an endpoint parabolic for q=2,4,8,16,32,64; count the two endpoints only once.",
    "why": "The exceptional automorphism in characteristic two exchanges P₁ and P₄. At q=2 only 12 classes derange, so a table lookup precedes the finite field sweep. Their number alone does not determine their mass.",
    "compute": "At q=2 sum the missed class sizes from the parabolic fusion. Otherwise let V be the union of W-conjugates of the endpoint Levi Weyl group and T_w=ker(qw−I) on the odd-order coroot torus. Compute δ=(1/1152)Σ_w |T_w∖⋃_{v∈V}T_v|/|T_w| using Smith forms for intersections, merging equal intersections.",
    "progress_signal": "Six exact fractions finish both endpoints. No larger field is needed: at least half the Weyl elements fix no long root, since the mean fixed-root count is one and fixed roots occur in opposite pairs. Each of the 24 positive-root kernels occupies at most 2/(q−1) of a torus, giving δ≥(1−48/(q−1))/2≥79/254 for q≥128."
  },
  {
    "idea": "Test ³D₄(q) on the parabolic with Levi derived subgroup SL₂(q³), starting at degree 819 for q=2.",
    "why": "At q=2 the order-13 torus generators already contribute 3/13. That is a lower bound, not a violation. The first action is small, and a regular-torus bound confines the remaining search to prime powers q≤41.",
    "compute": "At q=2 sum class sizes on the zero columns of the degree-819 character. In general let τ be triality, V=⟨s₁,s₃,s₄⟩, B the W(D₄)-conjugates of the elements of Vτ, and T_a=ker(qa−I) on the prime-to-characteristic coroot torus. Compute δ=(1/192)Σ_{a∈Wτ}|T_a∖⋃_{b∈B}T_b|/|T_a|. Stacking the defining matrices and taking Smith forms gives each intersection order exactly.",
    "progress_signal": "Report the full fraction, not just the generator contribution. The two Levi torus types have Weyl weights 1/12 and 1/4. The other types contribute at least their regular elements: with 12 positive roots and kernel fraction at most 2/(q−1) each, δ≥(2/3)(1−24/(q−1))≥2/7 for q≥43."
  },
  {
    "idea": "Compute both Sp₂ₘ(2) actions on quadratic refinements, m≥3, in one rank sweep.",
    "why": "The hyperplane and quadratic-form proposals describe the same two actions. Every symplectic element fixes some refinement, so a derangement for one sign fixes only forms of the opposite sign. The minus action at m=3 gives 4321/13440, leaving the plus action at that rank and both signs at higher ranks.",
    "compute": "For target sign ε, fix an opposite-sign form Q. For uniform h∈O(Q), put F=ker(h−I). Then δ_ε=E[2^(−dim F)·1{Q vanishes on F}]. Evaluate by summing, over each subspace isometry type T embedding in Q, the quantity Σ_j N_j(T)2^(−j)(−1)^r 2^binom(r,2)/|Isom(T)|, where r=dim T−j and N_j counts totally singular j-spaces. This is subspace Möbius inversion; Witt extension gives the isometry-group denominator.",
    "progress_signal": "Reproduce 4321/13440 for ε=minus at m=3 as a sign check. Record a separate exact fraction and margin for each sign; averaging them could hide a violation."
  },
  {
    "idea": "Test PSU_d(q) on nonsingular lines for q even and odd prime d not dividing q+1, prioritizing d≥5.",
    "why": "A small prime-order derangement mass need not mean a small total: at (d,q)=(5,2) the two are 2/11 and 5593/12672 respectively. The coprimality condition lets the full unitary cycle index count the simple group's action without a determinant correction.",
    "compute": "For a partition λ use c(λ)=q^(Σ_j(λ′_j)²)∏_i∏_{k=1}^{m_i(λ)}(1−(−q)^(−k)). Put A(u)=Σ_λ u^|λ|/c(λ), and restrict the sum to m₁(λ)=0 for B(u). Compute δ=[u^d](B/A)^(q+1)/(1−u), truncating at d: a nonsingular eigenline exists exactly when some norm-one eigenvalue has a size-one block.",
    "progress_signal": "Compare total coefficients, starting with (7,2) after the known (5,2) check. Degree d=3 needs no sweep: admissible q≥4, and irreducible elements alone contribute (q³−q)/(3(q³+1))≥4/13."
  },
  {
    "idea": "Close the A₂ₘ action on two interchangeable equal blocks, m≥3, without a parameter sweep.",
    "why": "An odd cycle of length j>m can neither fit in one block nor alternate between the two. These disjoint events exclude the entire branch that the logged unequal-block argument missed.",
    "compute": "For exact δ, enumerate even cycle types with multiplicities a_i. Sum 2/∏_i(i^a_i a_i!) precisely when [x^m]∏_i(1+x^i)^a_i=0 and some odd i occurs. The first condition rules out preserving a side; the second rules out swapping sides.",
    "progress_signal": "At m=3 only (5,1) contributes, giving 2/5. Uniformly, each odd m<j<2m contributes 1/j, doubled at j=2m−1. The harmonic-mean bound gives δ≥(m−1)/(3m+1)+1/(2m−1)>1/3, so no parameter violates the bound."
  },
  {
    "idea": "Close the PSL_{p+1}(2) extension-field normalizer action, p≥5 prime, using a simple 1-eigenvalue.",
    "why": "There is a stronger obstruction than the proposed torus-generator count. If g normalizes a semiregular subgroup C of order 3, then g² centralizes C, so ker(g²−I) is an F₄-space of even binary dimension. A simple root 1 of the characteristic polynomial of g would make that dimension one.",
    "compute": "The proportion with simple root 1 equals the fixed-vector-free proportion in GL_p(2), by the unique primary decomposition into a fixed line and its invariant complement. Subspace Möbius inversion gives Σ_{j=0}^p (−1)^j/∏_{i=1}^j(2^i−1). For exact total δ, sum rational-canonical class weights over types failing both normalizer tests: even multiplicity of every block size at every odd-degree factor, or even size of every block at every factor.",
    "progress_signal": "The alternating sum through j=3 is 1/3−1/21=2/7, and its remaining tail is nonnegative. Thus δ≥2/7>89/325 throughout; no full class sum is needed to exclude the family."
  },
  {
    "idea": "Close PSU_{3m}(2) on isotropic lines for all simple parameters m≥2 using the determinant-filtered series.",
    "why": "The value 1/9 at dimension three is inadmissible because the group is not simple. The exact coefficient formula also gives a uniform exclusion, rather than merely a sequence of checks above the threshold.",
    "compute": "Set P_a(t)=Σp_jt^j with p₀=1 and p_j=p_{j−1}/((−a)^j−1), and R=(1+t/3)P₂. Then δ=[t^(3m)]R³/(1−t)+2[t^m](1+t/27)P₈. The first term permits scalar eigenvalues only with multiplicity zero or one; the second imposes determinant one. At m=2 this gives 4453/10395.",
    "progress_signal": "Put L=1−2t²/9. In absolute coefficient-sum norm the recurrence gives ‖R−L‖₁≤2/81+(15/14)(1/1215+1/243)<1/32. Both norms are below 4/3, so ‖R³−L³‖₁<1/6. Since 3m≥6, the coefficient sum of L³ through degree 3m is (7/9)³. The determinant term has magnitude at most 2(1/567+1/243)<1/80. Hence δ>(7/9)³−1/6−1/80>89/325 for every m≥2."
  }
]

[
  {
    "idea": "Find a rank-one orbit annihilator through best operator-norm polynomial approximation; merge the fixed-compact and finite-ellipsoid versions.",
    "why": "A simple top singular value at minimizing residuals, together with a uniform gap, supplies both nonzero pins and compactness of one witness. This targets ordinary invariance directly. The unresolved issue is simplicity after optimization, not generic matrix simplicity.",
    "compute": "Set E=(R-p(T))K, with Ka=u and Kb=Tu. Verify Eb-TEa=[R,T]u, giving ||E||≥||[R,T]u||/(||b||+||T||||a||). Then derive ⟨w,T^kKv⟩=0 from optimality when the top singular pair is simple. Benchmark on a forward bilateral weighted shift with R=e₀⊗e₁* and diagonal finite ellipsoids.",
    "progress_signal": "One fixed compact K and rank-one R admit uniformly positive gaps and simple minimizing residuals at unbounded degrees."
  },
  {
    "idea": "Merge the lookahead moment-repair proposals into one explicit central-residue guard tag.",
    "why": "This is a low-cost test addressing the identified square-root alias without increasing repair norm. It does not by itself control defects along an infinite repair trajectory.",
    "compute": "Use v=√27·1_{a mod 27=13}·g(next digit), with g=(1,-2,1)/√2. Check reflection symmetry, unit norm, and vanishing mixed pairings through seven tail shifts. In the benchmark x=e_(d−1), D=9d, verify the repaired normalized moment at 6D is zero, calculate the surviving D−1 defect, and bound the entire intervening defect shell.",
    "progress_signal": "Exact elimination of the 6D alias plus a shell bound proportional to the old defect, followed by a summable estimate on one nested trajectory."
  },
  {
    "idea": "Seek a bounded rank-one commutator for W through uniformly bounded finite-section solutions.",
    "why": "Unlike a general commutator-annihilator search, an actual nonzero rank-one commutator would produce a rank-one perturbation similar to W and activate the determinant criterion. Uniform operator bounds and separate weak pins suffice for passage to the limit.",
    "compute": "For cylinder sizes 3, 9 and 27, solve [W_d,B_d]=u_d v_d* while minimizing ||B_d||, with unit legs pinned against fixed distinct mod-3 residue indicators. First verify the size-three certificate B=diag(1,-1,-1), whose commutator is e₁e₀* and whose optimal norm is one. Preserve all finite-section boundary terms.",
    "progress_signal": "Norm bounds remain uniform at increasing depths while both fixed coordinate pins remain positive."
  },
  {
    "idea": "Test self-moment-matching tags as a distinct alternative to guard tags.",
    "why": "Guard tags postpone interactions; matching tags could reproduce old cancellations across many future digit patterns. The finite tensor calculation is inexpensive, but carry errors and nested-trajectory costs remain unresolved.",
    "compute": "For N(x₀,x₁,x₂)=(0,x₀,-x₁), compare t=(1,1,1)/√3 and v=(1,-1,1)/√3. Verify identical self-moments (1,0,-1/3) and mixed squared-moment sum 2/3. Tensor s digits and establish the proposed carry-replacement error bound 2·3^(s/2)Σ_{j=L}^{L+s−1}2^(−2·3^j).",
    "progress_signal": "Exponential suppression of mixed moment arrays survives the actual wrapped action and yields summable repair costs on one trajectory."
  },
  {
    "idea": "Use positive trace-defect optimization to measure ordinary cyclic-orbit separation.",
    "why": "This avoids the log's hyperinvariance obstruction to commutator duality. Its limiting value has a direct geometric interpretation; obtaining a uniform positive value over a fixed compact witness budget is still the essential missing step.",
    "compute": "For strict contractions, prove finite-dimensional duality between minimizing tr((ee*−Nuu*+Y−TYT*)₊), with positive Y supported on E_N, and maximizing ⟨e,Ge⟩−N⟨u,Gu⟩ under 0≤G≤I and T*GT≤G on E_N. Include TE_N in the calculation. Verify convergence to dist(e,K_T(u))² and the bilateral-shift benchmark with optimum one.",
    "progress_signal": "Certified lower bounds persist at unbounded horizons for witnesses in one fixed compact unit-vector budget."
  },
  {
    "idea": "Search for a strongly compact, nonscalar monotone weighting of compression flags.",
    "why": "A strong limit of weighted flag complements would yield an invariant spectral subspace without requiring endpoint eigenvectors. The excluded shuffled-order construction should not be reused; feasibility must be demonstrated for different flags.",
    "compute": "Verify that G_n=Σα_k(I−P_k), with nonnegative weights summing to one, satisfies C_n*G_n^rC_n≤||T||²G_n^r for every positive integer r. Impose fixed coordinate-tail bounds and a positive difference of two quadratic forms. Benchmark the controls on the half-line path using G_n=(2I+C_n)/4.",
    "progress_signal": "One cutoff schedule and a nonscalarity pin remain feasible at unbounded compression sizes, giving strong subsequential convergence."
  },
  {
    "idea": "Use symmetric-extension semidefinite relaxations with a joint pin for the general finite-witness problem.",
    "why": "A joint pin prevents averaging from placing the two nonzero witnesses in different samples. The rounding identity is checkable independently; feasibility with one persistent compact budget is not established.",
    "compute": "Prove that coherent-state measurement and preparation on r symmetric copies of a d-dimensional second factor produces σ=(rρ+ρ_X⊗I)/(r+d). Check that each contraction-based squared-moment test increases by at most 1/(r+d), the first marginal is unchanged, and the joint pin retains at least r/(r+d) of its value.",
    "progress_signal": "Feasible extensions preserve a positive joint pin and one first-leg tail budget while total rounded moment loss tends to zero."
  },
  {
    "idea": "Classify two complementary low-complexity classes of weak polynomial limits: bounded normalized coefficient mass and bounded monomial count.",
    "why": "These extend the single-power classification without assuming arbitrary polynomial limits are understood. They would delimit viable cube-root searches, not exclude all bounded roots.",
    "compute": "First use probability barycenters of the weak closure of normalized powers to prove that bounded normalized ℓ¹ mass yields an absolutely norm-convergent power series. Separately, prove the fixed-K sparse-polynomial lemma: pass to 3-adic exponent limits, isolate distinct displacement clusters by contractive character averaging, and apply the single-displacement classification.",
    "progress_signal": "Any polynomial sequence converging weakly to a candidate cube root must have both unbounded monomial count and normalized coefficient mass tending to infinity."
  },
  {
    "idea": "Select Krylov invariant cuts by convergence of a filtered vector rather than by projection norms.",
    "why": "This retains signed resolvent cancellations and avoids requiring uniformly bounded Riesz projections. It must use actual Krylov sections, not the ternary cylinder sections distinguished in the log.",
    "compute": "Verify the Hessenberg resolvent identity r_m−r_n=(b_n/χ_n)(zI−T_m)⁻¹e_n, with consistent subdiagonal indexing. Integrate against a fixed polynomial filter on a common selecting contour. At Krylov sizes 3, 9 and 27, evaluate filtered-vector differences, a fixed nonzero coordinate, and dist(e₀,ran R_n).",
    "progress_signal": "A subsequence has summable filtered-vector changes while both the nonzero-vector pin and properness distance stay uniformly positive."
  },
  {
    "idea": "Merge the overlapping-digit cyclicity proposals into one adjacent-interaction decoder test.",
    "why": "This directly tests an entangled vector beyond independent-digit arguments. Success establishes cyclicity only for that vector, not for every vector of W.",
    "compute": "For F=−I+N−3N² and H_j=F_jF_(j+1), verify (H_j−I)^5=0 and the vanishing adjacent mixed quadratic coefficient on the constant product vector. Then prove, uniformly over finite intervals and small nonnegative s_j, ||∏exp(−s_jH_j)Ω||²≤exp(CΣs_j²) using connected runs. Treat the single bond crossing the actual decoder cutoff separately.",
    "progress_signal": "The interval-uniform estimate survives carry replacement and controls the actual tail of Σ_j(digit_j−1)(digit_(j+1)−1)/(j+1)."
  }
]

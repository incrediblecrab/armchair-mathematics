[
  {
    "idea": "Test the first k allowed by the second dominance inequality: λ=(4^r,2^r,1^r), μ=(4r−1,2r+4,r−3), 4≤r≤12, k=r+2.",
    "why": "This gives a full-polynomial test with at most 12 relevant partitions per instance. At k=r and r+1, two source variables cannot supply μ₁+μ₂=6r+3 boxes. At k=r+2 they can supply 6r+4, so the first admissible case is only one box inside the boundary.",
    "compute": "Throughout, write N=[s_λ]J_μ(q,q^k)/(1−q)^|μ|, [a]=(1−q^a)/(1−q), A_k=1+⋯+q^(k−1), and H_k(μ)=∏[arm+1+k·leg]. In three variables Y, extract the monomial coefficients of s_λ[A_kY] for μ≤τ≤β=(4r+4,2r,r−4) using dual Jacobi–Trudi. Eliminate in descending dominance order and multiply the P_μ coordinate by H_k(μ).",
    "progress_signal": "The first instance is ((15,12,1),(4^4,2^4,1^4),6). Inspect every coefficient through the reciprocity midpoint. For this and every test below, a hit requires (μ,λ,k,d) and the negative integer [q^d]N, independently reproduced by monic orthogonalization from (2.1), the cell product (1.1), and SSYT basis conversion. No such hit is currently known."
  },
  {
    "idea": "Run the inexpensive two-variable projections first at k=4, combining the logged two-row family with the rectangle-complement tests.",
    "why": "For (3m−2,3m−4)→(3m−3,2m−2,m−1), k=4 is the first unresolved specialization after the positive k=2,3 formulas. A second family has an exact zero control: for λ=(m^(2u−1)) and μ=(um−h,(u−1)m+h), 0<h<m/2, complementing at k=u leaves a single row and excludes μ.",
    "compute": "Start with (10,8)→(9,6,3) at k=4. For the complement family at k=u+1, put η=(2m−h,m+h); the desired N is q^(mu(u−2)) H_k(μ) N(η,(m³),k)/H_k(η). Start with ((11,9),(4^5),4), reducing to (7,5)→(4³), then use m=4,6,8 and u=3,4,5. A second two-variable seed is (5r,5r)→((2r)^4,r+1,r−1), 2≤r≤8: complementation forces zero at k=3; project directly at k=4 before increasing k.",
    "progress_signal": "Obtain full normalized polynomials at the first unexcluded k. In the reduced calculation the cell-factor ratio must be restored by exact division; a sign in that ratio is not a sign in N."
  },
  {
    "idea": "Scan the k=2 two-pairing family (2r+2,2r+1,2r)→(2r+1,2r+1,r+1,r), 4≤r≤20.",
    "why": "Removing the common rectangle leaves the same degree-three Macdonald polynomial for all 17 instances. The two opposite-sign pairings test a specific subtraction, and the cost per additional r is just univariate polynomial arithmetic.",
    "compute": "Compute U=P_(2,1)(Y;q,q²) from (2.1), u=[m_(1,1,1)]U, and Z=CT_Y(Δ U(Y)U(Y⁻¹)), where Δ=∏_{i≠j}(1−y_i/y_j)(1−qy_i/y_j) in three variables. With T=2r+6, expand N=6H₂(μ)q^r(1−q²){u(1−q^T)(1−q^(T−2))−(1−q^(T−1))²}/((1−q)³Z) exactly.",
    "progress_signal": "One fixed computation of u and Z yields a full sign decision for every listed r. Test the polynomial after division, not the signed expression in braces."
  },
  {
    "idea": "Search just beyond a vanishing tableau minimum, prioritizing the window where one finite computation covers every large k.",
    "why": "For λ=(m,m,m,m−1,m−2), μ=(2m−2,2m−3,m+2), 5≤m≤12, the minimum L=2m−3 contributes only s_(2m−1,2m−2,m). Using alphabet block 8 or later costs at least seven excess degrees, so k=8 settles offsets 0 through 6 for every k≥8.",
    "compute": "For k=2,…,8, eliminate q^(−L)s_λ[A_kY] in the three-variable P basis modulo q⁷ and multiply by H_k(μ) modulo q⁷. As a separate first-order control, use (2m−2,m+1,m+1)→(m+1,m,m,m−1), 4≤m≤9: the normalized degree-m coefficient must be 0 at k=2 and +1 at k=3. Test degrees m+1 through m+8 there.",
    "progress_signal": "For the first family, a nonnegative scan excludes the entire seven-degree window for all k, not just k≤8; k=1 vanishes. For the second, the 0 versus +1 control checks that the first-order basis correction was included."
  },
  {
    "idea": "Extend the all-k strip certificate to (8,7,3)→(3^5,2,1), not the already settled rectangle (3^6).",
    "why": "This reuses the established degree bounds while changing the target. For F=[s_λ]J_μ, F(1,t)=M(1−t)^8(1−t²)^7(1−t³)^3 with M>0. The associated interval convolution is strictly positive on [1,16], which guarantees a finite large-k cutoff without assuming that lower-order terms have positive signs.",
    "compute": "Recover F=Σf_ai q^a t^i by exact Cauchy projection. Reuse logged specializations and fill missing cases through k=52 by exact division. For k≥53 and d=jk+h, 1≤j≤15, sum f_ai·binom(d−a−ki+17,17) over a+ki≤d. Separate h=0,…,51 and set h=52+(k−53)v otherwise. Subdivide the v interval until the leading Bernstein coefficients are positive, isolate the roots in k of the resulting coefficient polynomials, and check the finite remainder. Below k use F(q,0); above the midpoint use reciprocity.",
    "progress_signal": "This yields either a certified negative integer or a complete all-k exclusion for the perturbed target. The same cutoff method can cover (6,4,2)→(3^4) and the unresolved k≥4 part of (10,8)→(9,6,3); use strips rather than enumerating up to a potentially enormous absolute-error bound."
  },
  {
    "idea": "Batch the repeated-root proposals into one quadratic-layer computation per source, sharing the target determinant where possible.",
    "why": "The two sources (10,8,6) and (11,8,5) with target (3^8) share root multiplicities at least (3,2,1) at t=q,q²,q³. For (13,3,2)→(3^6) use (2,2,1,1); for (12,11,9)→(4^8) use (4,2,1). In the last case the k=3 complement selects only (12,12,8), giving a zero missed by width.",
    "compute": "For each multiplicity vector b, verify exact division F=RG with R=∏_j(q^j−t)^b_j. Put S=Σj b_j, B=Σb_j, G_i=[t^i]G. For k beyond the last root and 0≤h<k, test [q^(2k+h)](∏_j[k−j]^b_j)(G₀+q^kG₁+q^(2k)G₂)/(1−q)^(|μ|−B). Start at k=4 for the shared target and k=5 for (13,3,2). For (12,11,9), test k=4,5,6 through floor((125+61k)/2) by direct projection.",
    "progress_signal": "The layer extraction is exactly [q^(S+2k+h)]N; higher layers cannot enter. If extending this test to the logged (3r−1,2r+1,r) family, retain r=4,5 only and start beyond its already certified linear band."
  },
  {
    "idea": "Use the shape-distance cutoff to test a quadratic layer beyond the usual d<3k limit: (5r,4r)→(3r,3r,3r), 2≤r≤4.",
    "why": "The tableau minimum misses μ. More importantly, every q^a t^i term of F has a+i≥δ=3r: a Schur Gram entry needs at least the diagram distance in the correction alphabet, and triangular elimination preserves this bound by the triangle inequality.",
    "compute": "Compute F modulo t³ by horizontal strips and a three-variable Schur alternant. For 3≤k≤6 and δ+2(k−1)≤d<δ+3(k−1), sum [q^a t^i]F·binom(d−ki−a+9r−1,9r−1) over 0≤i≤2 and a≤d−ki.",
    "progress_signal": "Every integer in this extended window is a coefficient of N itself. A nonnegative result excludes the window only; it does not settle the rest of the polynomial."
  },
  {
    "idea": "Merge the complementary-source searches into exact quotient tests, starting where only two smoothing factors disappear.",
    "why": "Complementation preserves the monic Schur coefficient but not the integral cell normalization. This permits testing a new source from an already computed dividend; positivity of that dividend does not imply positivity of the quotient.",
    "compute": "Start with (2m,m+1,m−1,1)→(2m−2,m+1,m,2), 3≤m≤9. Divide its N by [k][2m−1+4k] to obtain N for (2m−1,m+1,m−1)→(2m−2,m,m−1,2), 2≤k≤8; reuse the logged m=3 dividend where available. For the equal-area variant take μ=(2r,r+3,r−1,r−2), ν=(2r,r+2,r+1,r−3), 4≤r≤10. For either self-complementary target (r^5) or (r+1,r+1,r,r−1,r−1), recover N_ν by exact division of [r−1+3k][r+3k]N_μ by [r+2+4k][r−3+2k].",
    "progress_signal": "Inspect the quotient through its own reciprocity midpoint. A nonpolynomial cell-factor ratio, or a negative coefficient in its series expansion, is not a counterexample."
  },
  {
    "idea": "Test two-box transfers with two consecutive exact zero controls before computing further degrees.",
    "why": "At k=2, (5m−2,2m+1,2m+1)→(4m,2m,2m,m) misses the tableau minimum and cancels 2−2 at the next degree. The four-variable analogue (2m−1,2m−1,m+1,m+1)→(m^6) has no common one-box predecessor with its minimum shape, so its first correction also vanishes.",
    "compute": "For the first family use 3≤m≤12, divide the plethystic Schur function by q^m and eliminate modulo q⁹ in three variables. For the second use m=4,5,6 and k=3,4,5, divide by q^(2m) and eliminate modulo q⁷ in four variables. Multiply each projected coordinate by its H_k before testing signs.",
    "progress_signal": "Require zero at offsets 0 and 1 in both families. The new tests are offsets 2–8 in the first family and 2–6 in the second, where two transfers can interact."
  },
  {
    "idea": "Test a three-boundary move with a five-term Schur alternant: (3r+2,2r+1,r+1)→(3r+1,2r+1,r+1,1), 3≤r≤8.",
    "why": "All three dominance gaps are one, leaving only five monomial coefficients regardless of r. This is cheaper than an unrestricted four-variable conversion, though the known constant-term cancellation alone gives little evidence of a negative coefficient.",
    "compute": "For k=r−1,r,r+1 let M(γ) be the coefficient of x^γ in the normalized J_μ and a_i=e_i−e_(i+1). Compute by horizontal strips the polynomial M(λ)−M(λ+a₁)−M(λ+a₂)−M(λ+a₃)+M(λ+a₁+a₃), and inspect it through the reciprocity midpoint.",
    "progress_signal": "The constant terms must give 4−2−1−2+1=0. Only a negative coefficient of the complete alternant would change the present evidence favoring positivity."
  }
]

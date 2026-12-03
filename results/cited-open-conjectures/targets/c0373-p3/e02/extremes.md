{
  "reduction": "No counterexample is established. The supplied certificates exclude n ≤ 220, so 221 is the first unexcluded size, not a known failure. Structurally, three positive terms are necessary and sufficient for failure to be possible: for an isolated triple (a,b,c), x=b/√(ac) evolves as x ↦ x²−1 until it becomes negative. Thus the triple survives forever exactly when x ≥ (1+√5)/2. Inside a longer row, let A=L^j(P_n), R_k=A_k²/(A_{k−1}A_{k+1}), and d_k=1−1/R_k wherever the entries are positive. Then (L²A)_k/A_k⁴ = d_k²−(1−d_k)²d_{k−1}d_{k+1}. This is an exact five-entry test: failure after a nonnegative first step requires a central gap d_k smaller than its neighbors' geometric mean by the stated factor. Use the integer L formula directly at zeros. Conversely, once R_k ≥ r=(3+√5)/2, that site cannot be a site of first failure: the inequality persists there as long as the intervening rows remain nonnegative.",
  "extreme_profiles": "If d_{k+i} ∼ c_i n^(−p_i) for i=−1,0,1 with positive exponents and coefficients, the five-entry test is eventually negative if 2p_0 > p_{−1}+p_1, or, at equal exponents, if c_0² < c_{−1}c_1. Equal leading coefficients require finer differences. Two distinct extremes matter for LIS rows. The smallest leading curvature in the linear right-hand regime is (3+2√2)/n at k/n=2−√2; it predicts the observed certificate-depth doublings but is too smooth to cause fixed-depth failure. The Tracy–Widom window is a better target for a sign change: there the curvature and the second difference of its logarithm have the same order. A small positive curvature alone is not a counterexample.",
  "families": [
    {
      "idea": "Target the predicted certificate transitions: for j ≥ 6 take n=⌊2^j(3+2√2)/log r⌋+e, e ∈ {−1,0,1,2}, and k nearest to (2−√2)n.",
      "why": "Write u=n−k, α=k/n and C_k=log R_k. For fixed 1/2<α<1, P_{n,k} ∼ binom(n,u)²u! exp(−2u/k), and C_k=c(α)/n+O(n⁻²), where c(α)=2/α+1/(1−α). Its unique minimum is 3+2√2 at α=2−√2. The exact update C'_k=2C_k−Δ²log(1−exp(−C_k)), with Δ² the centered second difference, gives C_k^(j)=2^j c(α)/n+O_j(n⁻²) for fixed j. Extrapolation to growing j predicts a transition near n=2^j(3+2√2)/log r, about 194 at j=5. The extrapolation is not a uniform bound.",
      "compute": "For n<2k+2 the supplied upper-tail identity gives the integer sum P_{n,k}=Σ_{i=0}^u (−1)^i binom(2k+2i−1,i) binom(n,u−i)²(u−i)!. Compute it across the radius-(j+2) window and apply L on shrinking windows. The curvature asymptotic uses more than pointwise mass convergence: after division by binom(n,u)²u!, the summands tend to (−2u/k)^i/i! in the leading expansion, and their factorial ratios admit termwise expansions to each fixed order, dominated by polynomial multiples of B^i/i! on compact α-intervals.",
      "progress_signal": "Compare the exact local ratio with both r and 1. Crossing r near the predicted size explains delayed certification; crossing below 1 gives a negative integer at the next step. A local crossing of r does not certify the whole row."
    },
    {
      "idea": "Test the Tracy–Widom window on n=m⁶, m ≥ 3, k=2m³+ℓ with |ℓ| ≤ 8m.",
      "why": "The mesh is h=1/m and s=(ℓ−1/2)/m. Start with the GUE Tracy–Widom density g₀=f; set g_{j+1}=(g'_j)²−g_j g''_j. For smooth local mass asymptotics through the needed differences, (L^jP_n)_k/(n!)^(2^j) has leading term h^(3·2^j−2)g_j(s). Where g_j and κ_j=−(log g_j)'' are positive, κ_{j+1}=2κ_j−(log κ_j)''. Thus (log κ_j)''>2κ_j is a specific higher-order failure profile even though ordinary log-concavity holds. Weak convergence to Tracy–Widom does not justify the iterated asymptotic.",
      "compute": "Use the supplied Painlevé II representation to locate s where 2κ_j−(log κ_j)'' is smallest. At the nearest lattice indices, compute the original masses exactly as (n!)²[z^(2n)](D_k(z)−D_{k−1}(z)), D_k(z)=det(I_{a−b}(2z)), across the required window. Apply integer L simultaneously, shrinking the window by one on each side per step.",
      "progress_signal": "A negative continuum value selects a depth and lattice window. Only a specific (m,k,depth) with a negative integer from the determinant computation refutes the conjecture."
    },
    {
      "idea": "Exclude the growing far-left family n=m⁶, k=m, m ≥ 3.",
      "why": "Here log R_k=2m⁴+O(m² log m): the curvature grows rather than vanishes. In fact there is an exact sufficient test excluding a site at every depth, without computing any iterates.",
      "compute": "Let M=binom(n+k²−1,k²−1) and B=(k²/(k²−1))^n. The word and matrix RSK bounds in the supplied paper give k^(2n)/M ≤ #{LIS≤k} ≤ k^(2n). If B ≥ 4M, subtraction of the bound for k−1 gives P_{n,k} ≥ k^(2n)/(2M), while P_{n,k−1}P_{n,k+1} ≤ (k²−1)^(2n). Hence R_k ≥ B²/(4M²) ≥ 4. For n=m⁶, k=m, the test holds since log B>m⁴ and log(4M) ≤ log 4+(m²−1)log(2m⁶)<m⁴.",
      "progress_signal": "R_k ≥ 4 > r rigorously excludes first failure at this growing index. The same integer comparison, k^(2n) ≥ 4M(k²−1)^n, applies beyond the stated family."
    },
    {
      "idea": "Exclude the penultimate site k=n−1 for every untested n ≥ 221.",
      "why": "This site illustrates why an initial ratio below r need not be dangerous. Its initial ratio tends to 2, but its ratio after one step tends to 3. Exact hook bounds put it in the persistent region after that single step.",
      "compute": "Put x=P_{n,n−1}=(n−1)², y=P_{n,n−2}, z=P_{n,n−3}. By hooks, 4y=[n(n−3)]²+[(n−1)(n−2)]² and 36z=[n(n−1)(n−5)]²+4[n(n−2)(n−4)]²+[(n−1)(n−2)(n−3)]². The last three entries after one L step are y²−xz, x²−y, 1. In particular x∼n², y∼n⁴/2 and z∼n⁶/6.",
      "progress_signal": "The formulas give y≤x²/2 and z≥(n−3)⁶/6≥5x³/32; the latter follows from (1−2/(n−1))⁶≥1−12/(n−1)≥15/16. Hence x²−y>0 and (x²−y)²≥x⁴/4≥(8/3)(y²−xz). Since 8/3>r, whenever the first iterate is nonnegative, the penultimate site is already protected. No search at that site can produce a first failure."
    }
  ]
}

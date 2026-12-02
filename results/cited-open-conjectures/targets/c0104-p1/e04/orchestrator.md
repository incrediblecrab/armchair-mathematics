{
  "action": "deepen",
  "reason": "The Vandermonde quotient is symmetric in the column indices. Exploiting that symmetry reduces the first uncertified rank-7 layer from 6,435 gap-interpolation nodes to 66 partition nodes, making deeper layers accessible without restricting the column gaps.",
  "hypothesis": {
    "idea": "Test whether the normalized layer F(J) = [a^(d-p)b^p] M(I₀,J)(1;a,b) / Δ(J) has nonnegative coefficients in the factorial Schur basis.",
    "why": "Use basis elements B_μ(J) = det[(j_v)_{μ_(r+1-u)+u-1}]/Δ(J), with falling factorials. These are nonnegative on every admissible J by total nonnegativity of the Pascal matrix. Since deg F ≤ 2(d−D), only partitions of weight at most 2(d−D) and length at most r occur. At j_v = v−1+λ_(r+1−v), B_μ vanishes unless μ is contained in λ and is positive when μ=λ, so exact triangular interpolation suffices.",
    "compute": "Start with (r,d)=(7,25), all p≤12, then test (6,20), (5,16), (4,13), (3,11) and increase d where the certificate succeeds. If a basis coefficient is negative, evaluate F on partitions containing its index, varying the added rows and columns. Report a counterexample only if an actual evaluation is negative and the corresponding coefficient of x^(ΣI₀+ΣJ−d) a^(d−p) b^p is independently recomputed from (8.1)."
  }
}

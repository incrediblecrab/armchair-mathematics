{
  "action": "deepen",
  "reason": "No counterexample has emerged. For S₅, one finite calculation can settle every number of variable rows, including the unresolved multilinear sectors, rather than sampling another multidegree.",
  "hypothesis": {
    "idea": "Test whether any classical S₅ harmonic of total degree at most 10 fails to lift, separating both GL row type and S₅ column type.",
    "why": "The cutoff 10 is exact as an upper bound: put z_j=u·X_j. Modulo the invariant ideal, ∏(1−tz_j)=1, so h_i(z_i,…,z_5)=0. Taking coefficients in u reduces every monomial of column-i degree at least i to terms of lower degree in that column without changing earlier columns. Thus the classical quotient is spanned in degrees at most 0+1+2+3+4=10. Formal kernel dimensions cannot exceed classical ones. By the Cauchy decomposition, it suffices to test partitions λ of size at most 10 and length at most 5, independently of ℓ.",
    "compute": "For each λ form one pencil from S_λ(Q⁵) to the positive-Y-degree part of S_λ(Q⁶): send f to the positive-Y part of Σ_j(1+qE_j)f(X₁,…,X_j+Y,…,X₅), with E_j=X_j·∂_{X_j} applied after substitution. The coefficient of Y^a is exactly D_{q,a}f/a!, so no mixed equation is omitted. Split by S₅ type; start with column type (2,2,1) in degree 6 and the hook in degree 7. Compute exact classical rank R. Certify a jump by an explicit (R+1)-minor nonzero modulo a prime at integer q; for ties, use exact kernel lifts or rational-function rank, not sampled equality. Skip blocks of full classical column rank."
  }
}

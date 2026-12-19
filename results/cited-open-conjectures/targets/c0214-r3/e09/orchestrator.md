{
  "action": "deepen",
  "reason": "The evidence favors positivity. The decisive remaining step is to prove that the proposed slope integral is the derivative of the actual filling count: if that identity holds on every connected interval, the log-zeta formula gives positivity in every degree.",
  "hypothesis": {
    "idea": "For every connected skew shifted shape with k≥2, the one-extra and two-extra path minors give exactly the stated integrand q^r u^(λ₁−r−1)[1+(1−2u)T], including when r=0 or μ_r=1.",
    "why": "The residual recurrence bounds this integrand from below, but only if the path expansion has the correct zero entries and cofactor signs. Those are checkable symbolically, without extrapolating from sampled shapes.",
    "compute": "Start at positive integer t: prove the filling-to-path bijection and ordered endpoint pairing before polynomial continuation. At t=0, use λ_i>μ_i and connectedness (λ_{i+1}≥μ_i at fixed pivots) to justify the triangular pivot matrix, distinguishing impossible paths from binomial zeros. Derive the signed two-extra kernel directly from the finite sum over x>y of A^x C^y−C^x A^y, then extract the columns and match each omitted-base cofactor to T. Close the residual bound with its exact domains, including c=1, and check k=0,1 separately. If an identity fails, isolate its first explicit failing interval and compute the actual slope by strict chains; a failed bound alone is not a counterexample."
  }
}

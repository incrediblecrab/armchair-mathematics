{
  "action": "deepen",
  "reason": "Test arbitrarily long first rows without extrapolating from a finite scan. For each fixed core, the sign of the linear coefficient is the sign of an explicit integer polynomial in the extension length.",
  "hypothesis": {
    "idea": "A core with an irregular inner boundary may acquire a negative linear coefficient when its first row is extended, even though the previously tested cores stayed positive. Search connected cores with λ₁=λ₂+1, initially λ₂≤8, allowing every inner boundary.",
    "why": "For a connected shape with its first two rows occupied, μ₁≤λ₂ because the rows must overlap. Thus shortening the first row to λ₂+1 preserves the contact. Restoring L cells appends a chain whose only attachment is above the core's top-right cell v in the filling order. This covers every first-row length for those cores.",
    "compute": "Let m be the core size. By strict chains of threshold ideals, count A[a,b], the surjective weakly increasing core fillings onto {1,…,a+b+1} with v at level a+1. When v has actual value s in {1,…,t}, the contribution is A[a,b] binom(s−1,a) binom(t−s,b) binom(t−s+L,L). Summing over s by Vandermonde and extracting [t] gives H(L)=Σ A[a,b](−1)^(a+b)(a+b)!/b! · (L+b)!/(L+a+b+1)!. Multiply by D(L)=∏_{i=1}^m(L+i) to get an integer polynomial. Test its sign on integers L≥0 exactly: nonnegative monomial coefficients certify a core immediately; otherwise isolate the real roots and test the intervening integer ranges. For any negative hit, report λ, μ, L and independently verify H(L) by the original unrefined strict-chain sum."
  }
}

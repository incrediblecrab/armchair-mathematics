[
  {
    "idea": "Toward P, look for a different coordinate ℓ with Dℓ = 1, rather than trying to straighten the supplied slice s. Start when D fixes one ambient coordinate t and acts on the remaining coordinates by D(y) = N(t)y + b(t).",
    "why": "Under the cylinder isomorphism, any such ℓ pulls back to w + a for some a ∈ A. Thus R/(ℓ) ≅ A, and it suffices that ℓ be a coordinate. This puts no degree bound on s.",
    "compute": "Over ℂ[t], compute the Smith form of N and the ideal J = {λb : λN = 0}. If N has constant rank, its cokernel is free. For every c, b(c) is outside im N(c): otherwise D would vanish at a point despite Ds = 1. Hence the entries of the cokernel class of b generate the unit ideal. Bézout gives λN = 0 and λb = 1; complete the unimodular row λ over the PID to make ℓ = λy a coordinate.",
    "progress_signal": "Prove cancellation for the constant-rank class in every dimension. At rank jumps, the same computation gives an exact diagnostic: J = (1) if and only if a slice linear in y over ℂ[t] exists."
  },
  {
    "idea": "Toward not-P, construct a cylinder chart for the Russell cubic A = ℂ[x,y,z,t]/(x + x²y + z² + t³) by solving a Jacobian equation instead of guessing a polynomial inverse. Its known Makar-Limanov invariant ℂ[x] already supplies the nonpolynomial side.",
    "why": "Choose polynomials X,Z,T,U in four parameters with X² dividing X + Z² + T³, which determines Y. If the chart is birational and det J(X,Z,T,U) = X², it is étale: the target volume form is dx∧dz∧dt∧du/x². A birational étale chart is an open immersion. The factorial target cannot have a missing divisor, since its equation would pull back to a nonzero constant on affine four-space; normality then extends functions across the remaining complement and gives the isomorphism.",
    "compute": "Factor candidate Z² + T³ and retain nonconstant factors X with (Z² + T³)/X ≡ −1 mod X. Differentiating the defining relation shows Δ = det J(X,Z,T,−)/X² is a polynomial derivation. For each retained triple, test the ideal of its four coefficients before solving Δ(U) = 1 by linear algebra. As a calibration in parameters a,b,c,d, take X = −(a²+b³), Z = a + X²c, T = b: this gives Δ = 2a ∂/∂d.",
    "progress_signal": "A proper coefficient ideal rejects a triple for every degree of U, as in the calibration. A solution with ℂ(X,Z,T,U) = ℂ(a,b,c,d) gives the counterexample chart; a Jacobian solution alone does not."
  },
  {
    "idea": "Use finite-field point counts to exclude entire slice shapes s = F(x)y + G(x), starting with F = x₁⋯xₙ − 1 and arbitrary G.",
    "why": "The zero fiber of a genuine slice has polynomial cylinder. Spread that single isomorphism and its inverse over a finitely generated coefficient ring and reduce to a finite residue field. The reduced zero fiber must have exactly qⁿ points, a constraint stronger than its complex Euler characteristic.",
    "compute": "First prove the finite-field identity #V(s) = qⁿ − #V(F) + q·#V(F,G) by counting the possible y over each x. Thus q must divide #V(F), independently of G. For the proposed F, its zero locus has exactly (q−1)ⁿ⁻¹ points, coprime to q for every n ≥ 1.",
    "progress_signal": "A finite counting lemma plus descent excludes this family in all degrees of G. For n ≥ 2 the coefficient divisor is a torus of Euler characteristic zero, so the divisibility test detects an obstruction that its Euler characteristic misses."
  }
]

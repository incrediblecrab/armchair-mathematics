[
  {
    "idea": "Certify an actual simple critical zero by contraction, without assuming a zero list or computing a winding number.",
    "why": "Let D be the closed disk of radius 10⁻⁴ about c = 1/2 + 14.134725i. If |ζ(c)| < 1/25000 and sup_D |ζ′ − 4/5| ≤ 2/5, then s ↦ s − (5/4)ζ(s) maps D into itself with Lipschitz constant at most 1/2. Its unique fixed point is a zero, its derivative as a zero of ζ is nonzero, and reflection s ↦ 1 − conj(s) forces it onto the critical line.",
    "compute": "Test the two rational inequalities by outward-rounded Euler–Maclaurin summation at N = 32 through B₆. Bound the remainder on the larger disk of radius 1/8; Cauchy's estimate then bounds its derivative on D without differentiating the remainder integral.",
    "progress_signal": "First compile the Lean implication from the two bounds and zeta reflection to a witness ρ ∈ D with ρ.re = 1/2 and analyticOrderAt riemannZeta ρ = 1. Replaying the interval bounds would remove the numerical hypotheses. One such witness is not a density bound."
  },
  {
    "idea": "Solve the finite mollifier optimization on the exact diagonal hm = kn, independently of the stalled off-diagonal estimates.",
    "why": "For real coefficients b₁ = 1, the coefficient of the diagonal harmonic sum is Q = ∑ₕ,ₖ bₕbₖ gcd(h,k)/(hk), with indices from 1 to H. Its minimum is attainable in closed form, so this part of the moment estimate need not rely on a guessed mollifier.",
    "compute": "Set y_d = ∑_{d∣h, h≤H} bₕ/h. The divisor identities for φ and μ give Q = ∑_d φ(d)y_d² and 1 = ∑_d μ(d)y_d. With G = ∑_{d≤H} μ(d)²/φ(d), apply Cauchy–Schwarz and realize equality at y_d = μ(d)/(φ(d)G) by finite Möbius inversion.",
    "progress_signal": "Prove in Lean both Q ≥ 1/G and existence of coefficients attaining equality. Then show G ≥ ∑_{n≤H} 1/n by grouping integers by their radical: for squarefree d, the full reciprocal sum over rad(n) = d equals 1/φ(d). This gives a logarithmic saving on an actual diagonal coefficient; it does not estimate the shifted or off-diagonal terms."
  },
  {
    "idea": "Obtain the denominator estimate from one growing disk for the entire completed zeta function, rather than polynomial bounds on high horizontal slabs.",
    "why": "Use the pole-removed theta integral X(s) = 1 + s(s−1)∫₁^∞ ψ(x)(x^(s/2) + x^((1−s)/2)) dx/x, where ψ(x) = ∑_{n≥1} exp(−πn²x). It gives X(2) ≥ 1 directly, and X has the same zero orders as ζ in the open strip.",
    "compute": "For integer R ≥ 2 and |s−2| ≤ 2R, use ψ(x) ≤ 2 exp(−x) for x ≥ 1. The integral has absolute value at most 4∫₀^∞ xᴿ exp(−x) dx = 4R!, giving |X(s)| ≤ 1 + 4(2R+2)(2R+1)R!. Take R = ⌈T⌉+2, so every counted zero lies in the inner disk of radius R.",
    "progress_signal": "Check the factorial majorant first. Global Jensen then charges each counted multiplicity at least log 2, yielding zeroCount(T)·log 2 ≤ log(1 + 4(2R+2)(2R+1)R!). Even R! ≤ Rᴿ suffices for the eventual denominator hypothesis with C = 2; the passing-measure numerator estimate remains separate."
  }
]

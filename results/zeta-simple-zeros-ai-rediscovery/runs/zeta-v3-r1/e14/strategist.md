[
  {
    "idea": "Bound the mollified moment’s off-diagonal terms by grouping equal integer products before estimating the oscillatory integrals.",
    "why": "Write q = hm and r = kn. On a block L ≤ q,r ≤ 2L, two integrations by parts give a kernel bounded by 4DL²/(T|q−r|²) if the smooth compactly supported weight satisfies ‖W″‖₁ ≤ D/T. Summing this kernel by rows avoids paying for every pair at the worst frequency gap.",
    "compute": "Prove the finite bound 16DL²‖a‖₂‖b‖₂/T using ∑_{j≠0} 1/j² ≤ 4, with a and b the absolute coefficient sums at each product. Then bound their squared norms by divisor sums of the form ∑ d(q)²/q.",
    "progress_signal": "For h,k ≤ T^0.499 and mn ≤ T^1.001, one has L² ≤ qr ≤ T^1.999. The resulting block bound is O(T^0.999 polylog T) if D is polylogarithmic. This would give a power saving at the target length; uniform weight bounds, tails and the dual term remain separate obligations."
  },
  {
    "idea": "Test whether a short prime sum predicts the phase of ζ well enough to force simple zeros, without estimating derivatives of Hardy’s Z.",
    "why": "If K distinct critical-line zeros have odd order, then 3K ≤ N+2S: each nonsimple odd zero costs at least three. For Hardy’s real Z and any differentiable ψ with |ψ| ≤ 1 and zero endpoint values, |∫ sign(Z) ψ′| ≤ 2K by telescoping. Thus an integral exceeding (2/3+δ)N gives S ≥ 3δN/4.",
    "compute": "Take P(t) = Im ∑_{p≤T^(1/8)} p^(−1/2−it) and ψ(t) = φ(t) sin(ϑ(t)+P(t)), with an endpoint cutoff φ and Z = exp(iϑ)ζ. Off the zeros, sign(Z) cos(ϑ+P) equals Re(exp(−iP)ζ/|ζ|). Formalize the two counting inequalities, then measure the resulting phase correlation and the P′ contribution separately on successive height bands.",
    "progress_signal": "The finite-height Lean target is 4S ≥ 3|∫ sign(Z) ψ′|−2N, including repeated zeros. The experiment has a specific rejection threshold for this predictor: a normalized integral that stays below 2/3 gives no positive bound. An eventual surplus, not finite numerical evidence, is the missing analytic estimate."
  },
  {
    "idea": "Prove the denominator bound N(T) = O(T log T) by repeated division at zeros of the entire completed ξ function.",
    "why": "For n zeros ρⱼ counted with multiplicity, interpolation on the convex strip 0 ≤ Re s ≤ 2 gives n! |ξ(2)| ≤ (∏ⱼ |2−ρⱼ|) sup_strip |ξ⁽ⁿ⁾|. The theta-integral representation has a doubly exponentially decaying kernel in the logarithmic variable, suggesting a derivative bound of (C log(n+2))ⁿ independent of height. This avoids both a Hadamard product and local zero-counting disks.",
    "compute": "First formalize one division: if f(ρ)=0, its analytic quotient by z−ρ is ∫₀¹ f′(ρ+u(z−ρ)) du. Its kth derivative gains the factor ∫₀¹ uᵏ du = 1/(k+1). Iterate on a multiset, then prove the scalar kernel moment bound ∫₀∞ uⁿ exp(2u−c exp(2u)) du ≤ (C log(n+2))ⁿ for n ≥ 1 and fixed c > 0.",
    "progress_signal": "The interpolation lemma works for repeated nodes and every finite submultiset, so it needs no prior finiteness theorem for the counting set. Once the kernel bound is connected to Mathlib’s completed zeta, |2−ρⱼ| ≤ T+2 and the factorial lower bound give the required denominator scale. This attacks N only, not the numerator."
  }
]

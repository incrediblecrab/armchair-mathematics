[
  {
    "idea": "Target κ = 1/3 by differentiating a uniform shifted second-moment estimate with Cauchy's formula, rather than estimating differentiated off-diagonal sums term by term.",
    "why": "In the one-piece Levinson–Conrey bound, an affine Q gives a bound for simple critical-line zeros, not just on-line zeros. Rescaling the two independent complex shifts by log T makes the Cauchy radii fixed, so a uniform o(1) error remains o(1) after the mixed derivative.",
    "compute": "Take R=1, θ=499/1000, P(u)=u and Q(v)=1−21v/20. Formalize c=1+θ⁻¹∫₀¹∫₀¹ exp(2v)[Q(v)+θu(Q(v)+Q′(v))]² du dv. Only the integrals of exp(2v)vʲ for j=0,1,2 are needed. Separately prove the bidisc Cauchy error bound for the affine differential operators.",
    "progress_signal": "A Lean certificate c<1946/1000<exp(2/3) gives 1−log c>1/3. This settles the constant calculation; the uniform shifted-moment theorem and its affine simple-zero counting inequality must still be proved in Lean, not imported as axioms."
  },
  {
    "idea": "Count simple real zeros of F(z)=ξ(1/2+iz) by counting the displaced value-points F(z)=iη in the thin strip |Im z|≤η^(2/3).",
    "why": "At a simple real zero the unique displaced point moves O(η), so it stays inside. At a real zero r of order m≥2, the leading coefficient a is real and nonzero. Rescaling z−r by η^(1/m) gives the limiting equation awᵐ=i, none of whose roots is real. Every displaced point there therefore leaves the thin strip.",
    "compute": "First prove the exclusion lemma for F(z)=(z−r)ᵐg(z), with g analytic and g(r) real and nonzero, by a normalized-sequence contradiction. Use the local inverse for m=1. On a fixed compact height interval with nonzero endpoints, use compactness to exclude displaced points away from the real roots.",
    "progress_signal": "An exact eventual equality, for all sufficiently small η at each fixed height band, between its simple count and a single argument-principle count for F−iη. The remaining density target is a lower bound for that winding count; no interchange of the η→0 and T→∞ limits is justified or needed for the identity."
  },
  {
    "idea": "Bound the denominator using two samples of the completed zeta logarithmic derivative on the positive real axis, without a contour at height T.",
    "why": "Set Kₐ(u)=a/(a²+u²). For u≥0, the indicator of [0,1] is majorized by (10/3)(K₁(u)−K₂(u)/2)=10/((1+u²)(4+u²)). Thus two global smoothed counts suffice, even though subtracting two upper bounds would not.",
    "compute": "Prove the rational majorant and its finite-multiset consequence in Lean. Then compare the paired Hadamard terms at 1/2+aT with 2Kₐ(γ/T)/T: the horizontal displacement |β−1/2|≤1/2 gives relative error O(1/T) uniformly in γ for a=1,2. The real digamma asymptotic supplies the target ∑ρ mρ Kₐ(γ/T)∼T log T/4 over positive ordinates.",
    "progress_signal": "The two smoothed asymptotics imply zeroCount T≤(5/12+o(1))T log T by explicit arithmetic. The majorant and displacement estimate are independently checkable first steps; the completed-ξ product identity remains the analytic input. Here 5/12 is a denominator coefficient, not κ."
  }
]

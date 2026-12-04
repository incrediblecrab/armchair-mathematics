[
  {
    "idea": "Prove P via a finite noncommutative moment certificate. For degree d > 0, put qₓ(t) = p(te−x)/p(e) and Sₓ = Σᵢ xᵢXᵢ for self-adjoint generators with Sₑ = 1. Seek a positive truncated moment functional L through word length 4d that annihilates all degree-allowed word multiples of qₓ(Sₓ) and matches the normalized Newton sums of qₓ on Sₓᵏ for k ≤ 2d−1. Do not impose traciality.",
    "why": "On words of length < d, the forms L(u* Sₓ v) give one linear pencil. If all roots are positive, t is a square modulo qₓ, even at repeated roots, so the pencil is PSD. Boundary points follow by shifting x by εe. If a root is negative, a polynomial of degree < d interpolating its indicator gives a negative quadratic-form witness by the Newton constraints. Thus universal feasibility would prove P without requiring a determinantal power.",
    "compute": "Formalize the certificate-to-pencil implication first. Test it exactly on graphCubic_det at e = (1,1,1,0): normalized traces of words in its three-by-three pencil give rational moment data. Expand the identities in x coefficientwise so the next feasibility test is a finite SDP.",
    "progress_signal": "A Lean lemma producing IsSpectrahedral from the finite moment hypotheses, including repeated roots and singular moment matrices. An exact infeasibility certificate on another input would refute this strategy, not P."
  },
  {
    "idea": "Attack not-P with the explicit quartic p(t,x) = (t²−a(x))²−h(x), where a = 2Σᵢxᵢ² and h = x₁²x₂²+x₂²x₃²+x₃²x₁²+x₄⁴−4x₁x₂x₃x₄. Prove that no linear rectangular matrix C(x) has operator norm squared a(x)+√h(x).",
    "why": "AM–GM gives 0 ≤ h ≤ a², so the four roots in direction eₜ are real and the cone is t ≥ √(a+√h). A representing pencil, normalized at eₜ after deleting its common kernel, would give exactly such a norm embedding by symmetry under x ↦ −x. Conversely, any such C gives a pencil with diagonal blocks tI and off-diagonal block C. This tests the cone itself, allowing arbitrary sizes and multipliers.",
    "compute": "First prove that q² ≤ h forces every homogeneous quadratic q to vanish: test eᵢ+s e₄ for i ≤ 3, then the sign zeros (u,v,w,uvw) for u,v,w ∈ {−1,1}. Apply this to H = CᵀC−aI. Its largest eigenvalue must be √h; if its smallest were everywhere ≥ −√h, every unit-vector form vᵀHv would vanish. Then use the exact plane restrictions, e.g. a+√h = 2(x₁²+x₂²)+|x₁x₂| on x₃=x₄=0, to constrain the surviving singular subspaces.",
    "progress_signal": "A size-independent obstruction: every candidate embedding must have a squared singular value strictly below a−√h somewhere, even though its top value is prescribed everywhere. This is not yet a counterexample; the remaining target is to exclude embeddings with those extra inner branches."
  },
  {
    "idea": "Reduce P to spectral cones of nonsymmetric pencils in a single explicit normal form: a scalar matrix plus a strictly triangular linear pencil plus a rank-one linear correction with fixed column.",
    "why": "For d > 0 take ℓ(x) = Dₓp(e)/(d p(e)), the mean root of qₓ. Thus ℓ(e)=1 and ℓ ≥ 0 on the target cone. An extra determinant factor ℓᴺ⁻ᵈ is therefore harmless. Unlike an arbitrary determinantal multiplier, its entire spectrum and its effect on the cone are known in advance.",
    "compute": "Set y=x−ℓ(x)e. Encode the nonconstant monomials of p(e+y)/p(e) by disjoint paths so that this polynomial is 1+r(y)ᵀ(I−T(y))⁻¹b, with T strictly triangular and linear, r linear, and b constant. Homogenize to M(x)=ℓ(x)I−T(y)+br(y)ᵀ. Use the determinant lemma to verify det(tI−M(x))=(t−ℓ(x))ᴺ⁻ᵈ qₓ(t), first on a mixed cubic and then by induction on the path list.",
    "progress_signal": "An exact reduction: P is equivalent to spectrahedrality of the nonnegative-spectrum cones of these normalized all-real-spectrum pencils. The remaining positive target is a symmetric pencil preserving the least-eigenvalue sign, not a simultaneous symmetrizer of M; Jordan blocks need not be preserved."
  }
]

{
  "reduction": "Neither `answer_P` nor `answer_notP` is established. The supplied Lean lemmas reduce failure to one zero ρ = β + iT with δ = β − 1/2 strictly between 0 and 1/2. There is an exact analytic growth criterion: let ξ be the entire Riemann xi function, set X(w) = ξ(1/(1−w))/ξ(1), and expand X′/X = ∑ a_n w^n at 0. The map w = 1−1/s takes Re s > 1/2 onto |w| < 1. Every zero of X gives a pole of X′/X, so Cauchy–Hadamard gives P iff limsup |a_n|^(1/n) ≤ 1. This growth criterion and the deductions below are not additional Lean-verified results.",
  "extreme_profiles": "The smallest symmetry-compatible failure is one simple quartet β ± iT, 1−β ± iT: real zeros in (0,1) are excluded by positivity of the alternating eta series. The hardest member to detect has large |T| and tiny δ. Exactly, |1−1/ρ|² = 1−2δ/|ρ|², so this one zero forces limsup |a_n|^(1/n) ≥ (1−2δ/|ρ|²)^(−1/2). At large height it takes n of order T²/δ for the radial amplification alone to reach a constant factor. That is not a detection bound: conjugate poles can cancel in individual coefficients, though they cannot remove the pole. Neither a density-zero exceptional set nor agreement through a finite cutoff excludes this profile.",
  "families": [
    {
      "idea": "Prove eventual nonnegativity of the coefficients a_n (the shifted Li coefficients).",
      "why": "X′/X is analytic on the real interval [0,1), since ξ(s) is positive for real s ≥ 1. If the coefficients were eventually nonnegative and the radius R were less than 1, Pringsheim’s theorem, after subtracting a polynomial, would force a singularity at the positive real point R.",
      "compute": "Use the regularized Laurent expansion at s = 1 to obtain b_k = ξ^(k)(1)/(k! ξ(1)). The coefficients of X are c_0 = 1 and c_n = ∑_{k=1}^n binom(n−1,k−1)b_k for n ≥ 1. Then a_n = (n+1)c_{n+1} − ∑_{k=1}^n c_k a_{n−k}.",
      "progress_signal": "A sign bound a_n ≥ 0 for every n beyond one fixed index would exclude all off-line zeros. Positivity through any finite index does not."
    },
    {
      "idea": "Bound the same disk deficit 2δ/|ρ|² by a computable least-squares error.",
      "why": "On (0,1), put f_k(x) = (⌊1/x⌋ mod k)/k. Its Mellin transform is (1/k−k^(−s))ζ(s)/s, so at ρ every f_k has zero moment while the constant 1 has moment 1/ρ. Cauchy–Schwarz therefore forces E = ‖1−∑ c_k f_k‖₂² ≥ 2δ/|ρ|² for every finite fit.",
      "compute": "Fit rational c_2,…,c_N by minimizing the first M terms of the exact sum E = ∑_{m≥1} (1−∑_k c_k(m mod k)/k)²/[m(m+1)]. The omitted tail is at most (1+∑_k |c_k|)²/(M+1), so each fit gives a certified upper bound without evaluating ζ.",
      "progress_signal": "One fit with E ≤ e bounds every displacement up to height H by δ ≤ (1+H²)e/2. An explicit family with proved errors tending to zero would exclude even a single exceptional quartet."
    },
    {
      "idea": "Certify one zero in a shrinking rational rectangle strictly to the right of the line.",
      "why": "A rectangle contained in 1/2 < Re s < 1 contains no pole and no on-line zero. Positive boundary winding of ζ therefore certifies exactly the kind of witness required.",
      "compute": "At growing heights use rectangles whose horizontal widths are comparable to their distance from the line. Enclose ζ on whole boundary segments by Euler–Maclaurin with a rigorous remainder. Subdivide until each segment image lies in a disk avoiding zero, then compute the winding of a homotopic rational polygon. Shift the contour if a zero lies on its boundary.",
      "progress_signal": "One positive winding, formalized with its enclosures and the argument principle, would prove `answer_notP`. Zero winding excludes only the rectangles certified."
    }
  ]
}

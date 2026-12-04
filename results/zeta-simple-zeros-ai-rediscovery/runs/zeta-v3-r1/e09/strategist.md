[
  {
    "idea": "Use zero counts modulo 3 on a Gram mesh. For M disjoint height bins, let K_j count all zeros with multiplicity, N = ∑K_j, and C = ∑cos(2π(K_j−1)/3). The number S of simple critical-line zeros in the bins satisfies 9S ≥ 4M + 8C − 3N.",
    "why": "If A bins have count 1 modulo 3, then 3A = M + 2C. Such a bin either contains one zero, necessarily simple and on the line by reflection, or costs at least four zeros. Thus 3S ≥ 4A − N. Unlike collision energy, this statistic is bounded even in heavily occupied bins.",
    "compute": "Prove the integer inequality in Lean first, using `omega` per bin and then summing. On consecutive Gram points avoiding zero ordinates, the argument-count formula gives each cosine as cos(2Δarg ζ/3), with the canonically continued argument, not the principal argument. Compare this endpoint computation against counts from a certified zero list.",
    "progress_signal": "A checked finite inequality and agreement of the two computations. For cumulative meshes with M/N → 1, an eventual C ≥ 0 would give κ = 1/9; even liminf C/M > −1/8 would give a positive bound. The phase estimate is the missing analytic input."
  },
  {
    "idea": "Bound how many sign-changing intervals can be spoiled by triple zeros, rather than trying to certify a large derivative at each crossing.",
    "why": "For a real analytic Hardy function F, a sign-changing cell with no simple zero contains an odd-order zero u of order at least three. Taylor's integral remainder gives 20|F(x)|² ≤ |x−u|⁵ ∫cell |F‴|². A spoiled cell must therefore spend either third-derivative energy or a measurable length near level zero.",
    "compute": "Prove the following deterministic Lean lemma for equal-width cells with disjoint interiors and union U. If A cells have strictly opposite endpoint signs, 0 < r ≤ cell width, and B > 0, then the simple-root count is at least A − (∫U |F‴|²)/B − volume{x ∈ U : 20|F(x)|² ≤ Br⁵}/r. For a spoiled cell of energy at most B, intersect [u−r,u+r] with the cell; the intersection has length at least r even when u is near an endpoint.",
    "progress_signal": "The per-cell Taylor bound and the summed counting inequality are independently checkable. They identify a concrete zeta target: at width comparable to 1/log T, bound the two losses below the observed sign-cell count by a fixed fraction of N. No sign-cell proportion above one third is required."
  },
  {
    "idea": "Try to certify the whole band 14 ≤ Im ρ ≤ 26 using the positive Poisson sum for Re(ξ′/ξ)(2+it), without locating any individual root.",
    "why": "At its own ordinate, a double line zero contributes 4/3 to this sum. An off-line zero and its reflection contribute 1/(2−β) + 1/(1+β) ≥ 4/3. All other terms are nonnegative. A uniform strict upper bound of 4/3 therefore certifies both location and simplicity throughout the band.",
    "compute": "Prove the reflected-pair inequality in Lean, then certify |ζ′/ζ(2+it)| < 0.58 and Re ψ(1+it/2) < 2.59, where ψ is the digamma function. For the first bound truncate ∑Λ(n)/n² at 1024 with tail ≤ (log 1024+1)/1024. For the second truncate −γ + ∑y²/(n(n²+y²)) at 32 with y ≤ 13 and tail ≤ 169/(2·32²). The completed logarithmic derivative is then bounded by 3/196 + 0.58 + 2.59/2 − (log π)/2 < 4/3.",
    "progress_signal": "The two rational interval certificates are short, falsifiable milestones. Turning them into a theorem about Mathlib's zeta requires the positive Hadamard log-derivative identity for its completion. Even when completed, this certifies a finite band, not a positive asymptotic κ."
  }
]

[
  {
    "idea": "Reduce P to controlling the contribution of dependencies among Walsh monomials. Write p = a₀ + ∑ₛ aₛεₛχₛ with aₛ > 0. For a monomial sign vector ε, let B(ε) count the input coordinates i for which reversing all signs indexed by S ∋ i changes the threshold at that sign vector.",
    "why": "Under independent uniform ε, E[B] ≤ d√n. Order the coordinates of each S and perform each reversal in at most d slots. In one slot the groups reversed by different i are disjoint. Conditional on relative signs within each group, the threshold is affine in independent group signs, so the sum of crossing probabilities in that slot is ≤ √n. For the actual polynomial, cube averaging gives exactly I = E[B] + ∑ₜ B̂(T)χₜ(ε), where the sum is over nonempty families T whose sets have empty symmetric difference. Only this signed correction remains to bound.",
    "compute": "Formalize the slot inequality first. Then compute B and its Walsh transform for quadratic supports K₅ and K₆, using both equal and unequal integer weights. Here the surviving T are precisely even-degree edge sets, and K₆ needs only 2¹⁵ sign vectors.",
    "progress_signal": "A C = 1 proof for linearly independent Walsh supports, plus an exact table comparing the largest signed correction over cosets with the sum of absolute corrections. This tests whether cancellation between dependency terms is essential."
  },
  {
    "idea": "Try to disprove P by amplifying a polynomial that is usually zero, using lexicographic rather than equal-weight replication.",
    "why": "For a block q on b bits let ρ = Pr[q ≠ 0] > 0 and B = (I(1_{q≥0}) + I(1_{q>0}))/2. If its positive and negative masses agree, take the sign of the first nonzero among k independent copies, with a final fair bit on an all-zero input. Geometrically decreasing coefficients realize this rule at the original degree. Its influence is exactly B(1−(1−ρ)^k)/ρ + (1−ρ)^k: a reached block sees a fair fallback sign. Taking k = ⌈1/ρ⌉ makes an unbounded B/(d√(bρ)) sufficient for not-P. An extra sign bit u balances any q via uq, raising the degree by one and replacing B by B+ρ.",
    "compute": "Prove the finite cascade identity before searching. On small cubes, prescribe zeros on unions of parity slices, solve the resulting rational linear equations in degree-d Walsh coefficients, and compute ρ and B exactly for short integer kernel vectors.",
    "progress_signal": "Either obtain a growing family with an explicit amplification factor, or establish the sharper necessary condition B = O(d√(bρ)) for every block. The test rewards sensitivity relative to nonzero mass, not merely a large finite influence."
  },
  {
    "idea": "Prove a positive case using monotone inertia counts, starting with p(x) = det(A₀ + ∑ᵢ σᵢxᵢvᵢvᵢᵀ) for symmetric d-by-d pencils and σᵢ ∈ {−1,1}. These determinants are multilinear of degree at most d.",
    "why": "Orient coordinate i by σᵢ. Both the positive and the nonnegative eigenvalue counts are nondecreasing along every upward edge. If the threshold sign changes, at least one count changes, including when an endpoint is singular. Their sum is therefore a monotone integer label in [0,2d] that increases on every sensitive upward edge. Its 2d level cuts cover those edges, and each monotone cut has influence ≤ √n.",
    "compute": "Prove the reusable Lean lemma I(f) ≤ L√n from a monotone label in {0,…,L} that increases on sensitive upward edges. Instantiate it with the two inertia counts; use singular rational pencils as tie cases. The extension to test is to replace eigenvalue counts by counts of positive and nonnegative roots of t ↦ p(x+t·1) when its ordered roots move monotonically.",
    "progress_signal": "A C = 2 bound for the pencil class without a nonsingularity assumption, and a precise root-monotonicity criterion for extending it beyond determinantal representations."
  }
]

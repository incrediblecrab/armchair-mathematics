{
  "action": "deepen",
  "reason": "Two explicit nonbinary seeds close the unmatched rank-eight class at minimum Horn margin ≥21. Their row placements give a finite test for margins 2–20 without bounding partition parts. Use 25 runs on that test.",
  "hypothesis": {
    "idea": "Every remaining boundary in the unmatched class admits subtraction of a four-tableau seed with content (3,1,1) or (2,2,2).",
    "why": "Horn strictness gives νᵢ−λᵢ≥1 since μ₈=0, so p+3q=|μ|≥8. If q=1 then p≥5 and (3,1,1) fits the μ gaps; if q≥2 then (2,2,2) fits. For seed content τ of size k and any k-element row set S, take αᵢ=#{s∈S:s>i} and γᵢ=#{s∈S:s≥i}. Both have gaps at most one, so they fit strict λ and ν. The skew shape γ/α has one box in each of k distinct rows and columns: its LR words of content τ are exactly the lattice words, numbering 6 and 5 respectively. Taking S to be the first k rows gives |γ|≤21, hence every seed Horn margin is ≤21. At target minimum margin ≥21 the remainder is therefore Horn-feasible, and saturation and hive addition give at least five base hives.",
    "compute": "Generate all 56 five-row and 28 six-row placements. Compute each indexed Horn margin directly. In the unmatched class at minimum margin 2–20, require every gap-compatible placement to fail subtraction: for each such seed a, some rigid form H must satisfy H(b)≤H(a)−1. Solve this integer system without a part cutoff. Unsatisfiability closes the class. For any survivor, count base tableaux exactly before refining: a failed subtraction is not a counterexample. If the count is three, certify failure by four affinely independent rational feasible hives."
  }
}

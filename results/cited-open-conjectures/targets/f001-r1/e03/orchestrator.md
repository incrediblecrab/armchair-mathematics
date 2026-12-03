{
  "action": "deepen",
  "reason": "Rank 7 is settled for gaps in {2,3}. A recurrence that reuses each common tail makes a full-degree search in ranks 8 and 9 more promising than extending the high-degree boundary tests, where cancellation was weak.",
  "hypothesis": {
    "idea": "In higher rank, several negative Schur terms at the same degree may contribute to one monomial and outweigh its positive contributions. Test all 128 rank-8 gap words in {2,3}, then the rank-9 staircase and its single-gap changes from 2 to 3 or 4, always with last part zero.",
    "why": "The defining numerator factors as a tail numerator times ∏_{j=2}^m(x₁+t xⱼ). Expanding the latter in elementary symmetric functions lets one compute the exact signed Schur expansion by Pieri and straightening, without enumerating all 2^binom(m,2) numerator choices.",
    "compute": "Memoize Schur expansions by tail. For each tail term c_μ(t)s_μ and each vertical strip ν/μ of size q with length(ν)≤m−1, form b=(λ₁−q,ν)+ρ_m, padding ν to m−1 parts. Discard ties; otherwise add t^q c_μ(t) times the sorting sign to shape sort_desc(b)−ρ_m. At each degree k, test every dominant α dominated by at least one negative Schur shape; outside this union negativity is impossible. Compute the full signed Kostka sum at each target, record the largest ratio of negative to positive contributions, and independently verify any negative coefficient by fixed-content Hall–Littlewood branching."
  }
}

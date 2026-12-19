{
  "action": "deepen",
  "reason": "The first correction band is positive in the tested case, but that argument does not control overlapping corrections at deficits of 2k and above. The four-variable pair (6,4,2) → (4,3,3,2) is small enough to test those overlaps exactly for all k rather than sampling more specializations.",
  "hypothesis": {
    "idea": "For this pair, look for a negative coefficient at degree d = 22k + 15 − r with r ≥ 2k. Here 22 = n(λ′) and 15 = n(μ), so r measures the deficit from the exact leading degree.",
    "why": "The target is interior, neither a hook nor a two-column shape. Stripping the common column from the larger proposed pair also removes positive factors that could mask a negative coefficient.",
    "compute": "Compute A(q,t) = [P_(4,3,3,2)(t)]J_(6,4,2)(q,t) by four-variable triangular elimination. For A = Σ a_ij q^i t^j, the exact coefficient at d is Σ_{ki+j≤d} a_ij binom(d−ki−j+11,11). Check k ≤ deg_t A directly; above that cutoff, write d = hk+s, 0 ≤ s < k, and apply the chamber test from the earlier round. A negative Newton coefficient is not a witness: require explicit k,d giving a negative binomial sum, then verify it independently by specializing first and converting to the Hall–Littlewood basis."
  }
}

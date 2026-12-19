{
  "action": "deepen",
  "reason": "The evidence favors positivity, but size 12 is the first unexcluded size. One exhaustive computation can test all 77 source partitions at every positive k, rather than sampling selected families.",
  "hypothesis": {
    "idea": "Every normalized Schur coefficient at size 12 lies in ℤ≥0[q] for every positive k.",
    "why": "The arm sum is at most 66, so t=q^67 separates all bidegrees of each numerator. The existing two-prime reconstruction bound still holds, and the all-k certificate requires forward differences only through total order 11.",
    "compute": "For each dominated pair (μ,λ), reconstruct N=[sλ]Jμ from (2.1) and (1.1) at t=q^67. With A the arm sum, check 1≤k≤A directly and certify k>A using the fixed- and variable-remainder difference tables. A negative difference alone is inconclusive: report a counterexample only after finding explicit k,d and independently reproducing the negative coefficient [q^d sλ] from (2.1) at t=q^k."
  }
}

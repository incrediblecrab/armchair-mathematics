{
  "action": "deepen",
  "reason": "A Littlewood–Richardson reduction makes a one-sided gap search conclusive at each fixed rank and total degree: if any minor has a negative coefficient, a minor with rows (0,…,r−1) has a negative coefficient at the same degree.",
  "hypothesis": {
    "idea": "Search consecutive-row minors systematically by the partition encoding their column gaps, rather than sampling independently gapped row and column lists.",
    "why": "Write J(λ)_p=p−1+λ_{r+1−p}, padding partitions to length r. Applying the moment functional L(x^n)=m_n(t) in each of r variables to the alternant identity Δ²s_λs_μ=Σ_ν c_{λμ}^ν Δ²s_ν gives det H[J(λ),J(μ)]=Σ_ν c_{λμ}^ν det H[J(0),J(ν)]. The multipliers are nonnegative integers, and every term has total degree D=r(r−1)+|λ|+|μ|. This reduction retains shifts as well as gaps.",
    "compute": "For ranks 2 through 12, enumerate all partitions ν of excess E≤24 with at most r parts. For each column list J(ν), check every ordinary coefficient from k=2 through floor((r(r−1)+E)/2), sharing subminor computations across lists. Record completed (r,E) ranges: each excludes failures for all two-sided minors in that range. Recompute any negative hit directly from (8.1) and report I,J,k and the signed integer."
  }
}

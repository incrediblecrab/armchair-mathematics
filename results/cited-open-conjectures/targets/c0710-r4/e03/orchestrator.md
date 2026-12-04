{
  "action": "deepen",
  "reason": "Six hits give a genus-two constraint that the quartet rank tests do not see. An exact rational-point list for even one sextuple could exclude every pattern containing it, while each rational point also gives a direct test for a 13-hit progression.",
  "hypothesis": {
    "idea": "Some six-element subset S of H has a low-rank curve C_S: y² = ∏_{i∈S}(x+i) whose rational points can be determined exactly.",
    "why": "If a+iq=r_i² at all six indices, then x=a/q and y=(∏r_i)/q³ give a rational point on C_S. This requires no assumption that q is squarefree or bounded.",
    "compute": "Start with S={11,14,17,32,47} augmented by 0 or 52, then screen the remaining sextuples of H by 2-descent. Prioritize certified rank at most one for exact rational-point determination. For each finite x=u/v in lowest terms with v>0, group the positive u+iv for 0≤i≤56 by squarefree part d. Any group of at least 13 gives a=du, q=dv: list its square indices and verify the strict win over 12 at N=57. Conversely, mark S forbidden for nonzero hits only if a complete point list has no x giving all six entries the same positive squarefree part. Reuse such exclusions across patterns; a bounded point search is not an exclusion."
  }
}

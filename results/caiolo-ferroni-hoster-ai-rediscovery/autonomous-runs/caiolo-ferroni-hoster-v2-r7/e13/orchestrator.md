{
  "action": "deepen",
  "reason": "The one-line result leaves the mixed terms untested: a single flag can acquire labels from two intersecting lines at different ranks. Just 15 full-polynomial computations determine this two-parameter family for all positive integer multiplicities.",
  "hypothesis": {
    "idea": "In the rank-nine affine-line construction on F₃², put m generic supported columns on y=0 and n on x=0, retaining one on each other line and all nine identity columns. Test whether the mixed terms destroy real-rootedness.",
    "why": "For each line, a flag contains at most two of its labels before a flat contains the entire line span. Retaining those labels and enough others to make three works independently on both lines. Thus G is of degree at most two in each multiplicity once that multiplicity is at least three, and exchanging the axes exchanges m and n.",
    "compute": "Compute G by exact flat inversion at 1≤m≤n≤5, then form the bivariate Newton expansion about (3,3) and the univariate expansions on the strips m=1,2. Test every coefficient polynomial at the known separators (−∞,−3,−1/4,−1/22,0). Weak alternating signs for all coefficients, strict for the base term, certify the entire region. If that test fails, use the explicit quartic’s discriminant to locate candidate parameter regions; report a counterexample only at an integer pair whose independently recomputed G has an exact square-free Sturm deficit."
  }
}

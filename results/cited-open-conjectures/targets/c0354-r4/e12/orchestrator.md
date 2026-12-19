{
  "action": "deepen",
  "reason": "Test slack nine. The saturated case reduces to four one-variable inequalities, and the doubled slack-eight coefficient filter leaves at most 486 parameter pairs for the unsaturated search. Neither step assumes the nine-bit optimum doubles.",
  "hypothesis": {
    "idea": "Every saturated nine-bit trace is bounded by one of two neighboring products; no unsaturated table strictly beats the best split.",
    "why": "Orient a saturated run to have length 2a, reversing and complementing if needed. Put k=5−a, d=p+2a, e=q+2k−1. The boundary-layer upper bound is U=L(d,a)L(e,k−1)+binom(e,k)Σ_{i=0}^a binom(d,i)max(i/d,k/e). For a=0 or ae≤kd, U equals P0=2L(d,a)L(e−1,k−1). Above that cutoff compare P1=2L(d−2,a−1)L(e+1,k). The scaled gap e(P1−U)/binom(e,k) is nondecreasing in e: L(e−1,k−1)/binom(e−1,k−1) decreases, and the total positive-part slope is at most L(d−1,a−1)≤2L(d−2,a−1).",
    "compute": "Check P1≥P0 exactly at the rational cutoff e=kd/a for a=1,2,3,4 and all p≥1 by clearing positive denominators. For unsaturated tables, double the (1,1) Newton budgets, regenerate the surviving pairs, and solve the nine-bit weighted clique problems only to the threshold M+1. Retain checkable upper certificates for exclusions. For a strict gain, emit the trace table, verify both compatibility inequalities including self-pairs, and compare its exact score with every split."
  }
}

{
  "action": "deepen",
  "reason": "The exhaustive scan varies shape but stops at k=3; the all-k scan covers only 13 selected pairs. Test every dominance pair through size 9 for all k. This targets a failure that first appears when adjacent q-layers separate, without guessing which shapes or k to sample.",
  "hypothesis": {
    "idea": "A coefficient positive at k=2,3 may turn negative near a layer boundary d=ki+s as k grows. The bivariate numerator determines exactly where this can happen.",
    "why": "One basis conversion per size gives every numerator. Set H_{νλ}=[s_ν]J_λ[X/(1−t);q,t] and K_{νμ}=[s_ν]Q′_μ(t). Since Q′_μ=b_μ(t)P_μ[X/(1−t);t], the unnormalized numerator is A_{λμ}=b_μ(t)(K⁻¹H)_{μλ}. This also provides a check independent of the Schur Gram scan.",
    "compute": "Process sizes in increasing order and cross-check A at k=2,3 against the existing scan. For each nonzero A let B=deg_t A. Test k≤B+2 by exact division, then apply the reported band/gap certificate for k≥B+3. If a forward difference is negative, inspect the actual coefficient polynomial on that band or gap; the difference alone is not a witness. Verify any candidate by independently extracting the same negative coefficient at explicit (λ,μ,k,d) from the specialized Gram transition."
  }
}

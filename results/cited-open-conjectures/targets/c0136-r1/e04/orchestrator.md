{
  "action": "deepen",
  "reason": "Settle (g,p)=(21,7) across all 966467 partitions of 60 rather than testing another slice. The known exponent-7 witness makes this decisive: one failure disproves the conjecture, while exhaustive vanishing proves equality at this pair.",
  "hypothesis": {
    "idea": "Test whether every admissible genus-21 integral I satisfies ν₇(I)≥−7 using a single modular DVV computation.",
    "why": "Set Q=∏ᵢ(2aᵢ+1)!!, B=QI, and s=ν₇(Q). In the DVV recursion for B, join coefficients are 2aⱼ+1 and handle and splitting terms have coefficient 1/2. The base values are dyadic, so no division by 7 is needed. A violation occurs exactly when s>7 and B is nonzero modulo 7^(s−7).",
    "compute": "Memoize normalized DVV modulo 7^23 on sorted profiles. This precision suffices because ν₇((2a+1)!!)≤(a−1)/2 for a≥2, so s≤30. Enumerate partitions λ of 60, set aᵢ=λᵢ+1, skip s≤7, and test the residue at precision 7^(s−7). Recompute the first nonzero case as an exact reduced rational; if none exists, report ν₇(D₂₁)=7."
  }
}

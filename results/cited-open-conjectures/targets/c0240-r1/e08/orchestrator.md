{
  "action": "deepen",
  "reason": "Search for a local family that beats the star only after amplification across cosets. This can produce a counterexample with arbitrarily large complement from a small cyclic group, even when the exact maximum in that group is already known.",
  "hypothesis": {
    "idea": "For some B in Z/h of size b, there is a nonempty B-translate-intersecting family I with |N| < (2^b−1)|I|, where N consists of all sets incompatible with at least one member of I. Put R = 2^(Z/h) ∖ (I ∪ N).",
    "why": "In Z/(mh), use the pattern mB and read the m cosets of the order-h subgroup in residue order. Accept a set iff its first coset state outside R exists and belongs to I. For two accepted sets, at the earlier exit one state is in I and the other is in I or R, so their intersection contains a translate of mB. The density tends to |I|/(|I|+|N|), strictly above 2^(−b) under the proposed inequality.",
    "compute": "Search affine representatives for h≤24, prioritizing complements of size 9 and 10. Skip patterns with a verified partition into incompatible cliques of size 2^b, since each selected state then forces 2^b−1 distinct neighbors. Compress states by realized witness mask W with exact multiplicity w_W. Maximize (2^b−1)Σw_W x_W − Σw_V y_V over binary variables: forbid selecting disjoint masks together, forbid selecting the empty mask, and impose y_V≥x_W whenever V and W are disjoint. For a positive optimum, reconstruct I and recompute N directly. With q=2^h, iterate f_0=0, f_(m+1)=|I|q^m+|R|f_m until 2^b f_m>q^m. Return the base masks, m, embedded pattern, and this finite integer certificate; the limit alone is not the certificate."
  }
}

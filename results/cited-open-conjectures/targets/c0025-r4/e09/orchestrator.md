{
  "action": "deepen",
  "reason": "The search by group order stops at PSU₄(3), but the sharp Tits action has degree only 2925. Searching by permutation degree instead reaches larger simple groups and tests their actions directly, without TomLib or subgroup fusion data.",
  "hypothesis": {
    "idea": "An untested primitive action of degree at most 4095 violates the bound. Start with G₂(3) of degree 364 and ³D₄(2) of degrees 819 and 2457, then scan the remaining simple entries in the primitive-group catalogue.",
    "why": "Maximal stabilizers suffice, so a primitive catalogue loses no candidate within the degree cutoff. The recent Ree-family exclusion does not cover these split and triality hexagon actions.",
    "compute": "For each explicit permutation group G of degree n, sum the sizes of conjugacy classes whose representative moves all n points to obtain D. Use the degree-2925 Tits action as a control: D must be 4921344. For any negative value of 325D−89|G|, record the catalogue ID and fixed-point-free class sizes, check that all class sizes sum to |G|, and retain the exact margin. Report unresolved entries separately from exclusions."
  }
}

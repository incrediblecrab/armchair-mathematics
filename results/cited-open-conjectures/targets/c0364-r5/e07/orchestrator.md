{
  "action": "deepen",
  "reason": "The evidence favors KTT. The two reported rank-eight s=8 gaps are worth testing because a finite calculation can settle each entire gap pattern, not just triples below another size cutoff.",
  "hypothesis": {
    "idea": "Every strict boundary in the remaining s=8 patterns dominates a boundary with four unit hives. Test this on the minimal strict boundaries.",
    "why": "For a fixed pattern, let S be the lattice semigroup of its closed LR cone. If b=g+r with r in S, saturation gives an integral hive for r; adding it to four distinct hives for g gives four for b. Thus four witnesses at every minimal strict boundary exclude the whole pattern.",
    "compute": "Regenerate the s=8 patterns rather than inferring the two representatives from aggregate counts. For each orbit not already covered by explicit witnesses, form the normalized cone of (b,t) with integer t>=0: retain trace and zero-gap equalities, and require each designated positive gap and each strict Horn slack to be >=t. Compute its degree-one Hilbert basis elements. Every (b,1) decomposes into exactly one such (g,1) plus a degree-zero residual. Enumerate LR tableaux at each g, retaining four witnesses or an exhaustive count below four. For any count of three, compute the exact hive dimension; if it is at least three, enumerate dilations until the count differs from both laws and retain the explicit triple, M and counts."
  }
}

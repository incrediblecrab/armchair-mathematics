{
  "action": "deepen",
  "reason": "Target the remaining slack-17 pairs before increasing the slack. The existing layer bounds treat trace counts separately; fixing only part of each outer block gives inequalities that couple many layers in a relaxation with just 45 variables.",
  "hypothesis": {
    "idea": "Partial-block slice bounds may rule out a strict winner even when the separate layer maxima sum to more than the best product. Test (25,4,4) first, then apply the same cuts to the residual list.",
    "why": "Fix a pattern with u omissions in the first i≤p positions and v inclusions in the last j≤q positions. Every prefix witness lies between the removed blocks. Removing them subtracts i−2u from its prefix ones surplus and j−2v from its suffix zeros surplus. The remaining slice is therefore a (p−i+2u,q−j+2v)-family on n−i−j positions. Its slack is 17−2(u+v), at most 15 whenever u+v>0.",
    "compute": "Let C_ab count selected traces in layer (a,b). For each fixed pattern impose Σ_ab binom(p−i,a−u)binom(q−j,b−v) C_ab ≤ M(n−i−j,p−i+2u,q−j+2v), taking out-of-range binomials as zero. Use certified upper bounds on the right; for u=v=0 use only independently bounded smaller instances. Maximize Σ_ab binom(p,a)binom(q,b)C_ab in each zero- or single-top branch. Save exact dual certificates for bounds below B+1. If a branch survives, search its actual trace types: only a self- and pair-passing list of exact weight greater than B is a counterexample."
  }
}

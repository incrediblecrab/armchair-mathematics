{
  "action": "extremes",
  "reason": "The affine G₂ near miss has ℓ(w)−ℓ(x)=6. Search by this gap rather than by ℓ(w): at fixed gap, the corrected lookup test depends only on the top few ranks, even when w has arbitrarily large translation.",
  "hypothesis": {
    "idea": "Test whether any full-flag affine G₂ interval of gap at most six has a zero-defect bottom, a positive vertex above it, and no positive upward reflection neighbor. Include all tops, not just spherical trims.",
    "why": "For h=ℓ(w)−ℓ(v), exactly ℓ(v) reflections take v downward, so q_w(v) is the number of upward reflection neighbors in [v,w] minus h. Thus the top six ranks below w, together with w, suffice to compute every required defect exactly.",
    "compute": "Write w=t_λu, enumerate the 12 finite Weyl parts u, and leave the two coroot coordinates of λ unrestricted. Generate six layers of downward covers using y=s_{α,k}v and ℓ(y)=ℓ(v)−1. The affine length formula is a sum of absolute values of integer affine forms, so these conditions are Presburger-definable. Within the layers, recover all upward edges by testing whether yv⁻¹ is an affine reflection, not just whether y covers v. First reproduce the logged gap-six source and its two degree-21 neighbors. Then search gaps one through six for a failure; certify any model with reduced x,w, a positive z, and exact degrees at x and every upward neighbor. Report a gap as excluded only if the unrestricted translation search completes."
  }
}

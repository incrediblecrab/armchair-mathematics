{
  "action": "deepen",
  "reason": "The evidence favors positivity, but the first-band certificate does not control the signed contribution in the second band. That band can be tested for every k using only three t-coefficients, starting with the 58 long targets for μ=(6,4,3,1).",
  "hypothesis": {
    "idea": "Test whether any of these targets has a negative coefficient at d=2k+r, 0≤r<k, without assuming the minimum occurs at k=r+1.",
    "why": "Write k=r+1+s. The exact coefficient is B(r,s)=G₀(3r+2+2s)+G₁(2r+1+s)+G₂(r). Here A=24 and n=14, so each Gⱼ(u) is polynomial of degree at most 13 for u≥24. This leaves one finite square, 24 univariate tails, and one polynomial quadrant.",
    "compute": "Obtain X₂=[t²]Jμ from the same Gram system as X₀,X₁: for β<μ solve (M₀X₂+M₁X₁+M₂X₀)β=0. In M₂ the power-sum weight relative to M₀ is binom(m₁(ρ)+1,2)+m₂(ρ); set the top coordinate from (1.1). Evaluate B exactly for r,s<24. Test the tails r<24,s≥24 and the quadrant r≥24,s≥0 by forward differences at their lower corners. Nonnegative differences certify a region; a negative difference does not refute it. Promote only a negative B(r,s), independently recomputed at its explicit λ,k,d from (2.1) and (1.1)."
  }
}

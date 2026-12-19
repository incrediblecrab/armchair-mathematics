{
  "action": "deepen",
  "reason": "Test 39, the first unresolved modulus. A counting argument eliminates the largest branch of the proposed search: if ±13 are the only close shifts, distance five cannot survive the mean bound, and distance four forces a single overlap profile.",
  "hypothesis": {
    "idea": "Every B in Z/39 with H>2/3 admits a binary basis certificate. Test this without restricting the family to be symmetric.",
    "why": "Write d(t)=|(B+t)∖B|. For aperiodic B with d(t)≥6 outside 0,±13, if d(13)≥5 then H≤2/32+36/64=5/8. If d(13)=4, let a count the other shifts at distance six. Then H≤(52+a)/128, so H>2/3 forces a≥34 by evenness. Taking k=min(|B|,39−|B|), the identity Σ_t d(t)=k(39−k) gives 224≤k(39−k)≤212+2k. Thus k=7, and equality at the lower bound forces all 36 other distances to be exactly six.",
    "compute": "Handle periodic masks separately using distinct translates in H. For aperiodic masks, normalize any close shift outside ±13 to 1 or 3 and enumerate at most ten change edges. The remaining branch needs only d(13)≤3 and the exceptional seven-point profile above. Affine-deduplicate, filter by exact H, then try order-3, order-13 and unrestricted binary labels; verify every translate rank and use duality for complements. If a class resists, test exact witness signatures. Report a counterexample only with a pairwise-compatible family and an exact count strictly above the star."
  }
}

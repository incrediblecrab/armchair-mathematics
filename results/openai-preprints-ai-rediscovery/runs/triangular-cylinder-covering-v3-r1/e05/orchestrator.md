{
  "action": "extremes",
  "reason": "The fractional deficit uses all three opposite-edge pairings. Before trying to round it, determine whether a one-fold cover can mix those pairings even at zero tilt without paying an area penalty. The equality conditions give a concrete test that the fractional relaxation misses.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Every minimum-cost one-fold cover of the regular tetrahedron using its six edge directions is, up to null sets and merging parallel bases, a single opposite-edge pairing. Seek a quantitative penalty for departing from all three such covers.",
    "why": "Equality in the edge-density bound forces multiplicity one almost everywhere and permits an edge base only where its two complementary barycentric coordinates sum to at most 1/2. These constraints couple the six Boolean base indicators, not just their integrals.",
    "compute": "Fix λ_k=t<1/4. Where the other three coordinates x,y,z are all below 1/2−t, exactly three edges are eligible. Their indicators satisfy f_t(x)+g_t(y)+h_t(z)=1 almost everywhere on x+y+z=1−t. Prove the measurable functions are affine with common slope, hence constant because they are Boolean. This selects a partner for k at t: the other vertex omitted by the chosen edge. Next place k,l at the two smallest coordinates t<u with t+2u<1/2. Either remaining vertex can be dominant (>1/2); testing both choices forces the partners at (k,t) and (l,u) to specify the same perfect matching. Use Fubini to propagate one matching globally. Then quantify the argument away from the boundary strips to bound the excess cost in terms of base-area distance from the nearest pairing. Treat extension to tilted axes separately; arbitrary Borel bases have no uniform translation-continuity rate."
  }
}

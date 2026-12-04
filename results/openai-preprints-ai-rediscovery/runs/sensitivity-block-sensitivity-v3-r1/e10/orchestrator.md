{
  "action": "synth",
  "direction": "bound",
  "reason": "Combine the influence gap with the regular-quartet argument to exclude every degree-at-most-four seed with s₀=2 and s₁≥5 from amplification by OR copies. Only s₁=6 needs a structural argument; it does not require the address enumeration from epoch 9.",
  "hypothesis": {
    "idea": "Prove that s₀≤2 and s₁≤6 force fractional packing weight q≤12 at every false base for F₂-degree at most four.",
    "why": "Write W for the active coordinate count. Since 2q≤W+2, a violation needs W≥23. Total influence is at most 3. Each active direction has influence 1/8 or at least 3/16, so at most two directions are exceptional. If every quartic monomial meets the exceptional set, freeze it at the base: the remaining cubic has at most 12 active directions and packing weight at most 7. Blocks meeting the frozen set contribute at most 2 more. Otherwise a quartic monomial has four regular directions. Every parallel four-face then has exactly four boundary edges and hence a singleton minority. That singleton must be true since s₀<4. Its address bits are affine in the exterior bits by the degree bound, so every active exterior direction crosses at the singleton. Its four internal crossings leave room for only two exterior directions, contradicting W≥23.",
    "compute": "Formalize the two branches against a common fractional-packing restriction lemma. Then close the OR-copy corollary arithmetically: for v=s₁=5, W≤22 gives q≤12≤max(2t,5)²/t for every positive integer t; for v≥7, W≤32v/(v+2) gives q≤2v≤max(2t,v)²/t. This excludes the seed class, not ¬P in general."
  }
}

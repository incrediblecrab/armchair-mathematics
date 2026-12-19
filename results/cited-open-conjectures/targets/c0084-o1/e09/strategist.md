[
  {
    "idea": "Look for a corank-five failure in the hyperbolic group with m_ab=3, m_bc=4, m_ac=∞, taking J empty and imposing no restrictions on the top word.",
    "why": "Five is the first possible corank: vertices of corank at most two have zero defect. At corank five, a hidden positive vertex z must therefore lie exactly two ranks above x. It cannot be a reflection neighbor by parity, and every upward neighbor of x other than a cover has corank at most two.",
    "compute": "Enumerate all distinct tops through length 12. Work backward from corank-three vertices z: keep exactly those for which the number of upper covers below w plus the indicator that wz⁻¹ is a reflection exceeds three. Descend two covers from each retained z. For each resulting x, compute defect at x and at every upper cover of x, including covers not below z. Count all upward reflection edges by deleting each letter of a reduced word at its upper endpoint and deduplicating endpoints.",
    "progress_signal": "For zero-defect starts reached this way, histogram the number of positive covers. A zero bin entry gives a witness; record reduced words for x,z,w and the full upward-star counts. If there is no entry, the run excludes every corank-five failure in this group through the tested top length."
  },
  {
    "idea": "Test x=e in the even hyperbolic triangle m_ab=4, m_bc=6, m_ca=∞, targeting positive vertices whose words contain each generator an odd number of times.",
    "why": "Generator parities give a well-defined map to (Z/2)³. Every reflection has the color of a single generator, so a vertex of color 111 is invisible from e even though its length is odd. This tests a reason for missing a detector that length parity alone cannot see.",
    "compute": "For tops through length 12, build I_w by subwords. Discard tops unless the number of distinct reflections in I_w equals ℓ(w), so q_w(e)=0. Then compute S=2Σ_{v∈I_w}ℓ(v)−ℓ(w)|I_w|. This equals Σ_v q_w(v), since each v has exactly ℓ(v) downward edges. For S>0, compute defects at every actual reflection in I_w, not every vertex of singleton color, and locate a positive vertex explicitly.",
    "progress_signal": "Among tops with S>0 and q_w(e)=0, record the minimum number of positive reflection vertices and the colors of the positive nonreflections. Minimum zero certifies failure; a positive vertex of color 111 identifies the proposed mechanism."
  },
  {
    "idea": "Cut a spherical affine B₃ interval on both sides. For λ=(n,n−1,1), let H=max(W₀t_λW₀) and take the ordinary top w=s₁Hs₃, where s₁ swaps the first two coordinates and s₃ negates the third.",
    "why": "The spherical search kept whole finite Weyl cosets. This top cuts through cosets on both sides, at a long-root wall and a short-root wall. Since λ is regular for n≥3, ℓ(w)=ℓ(H)−2. Thus a surviving vertex u becomes regular exactly when the cut removes q_H(u)+2 of its neighbors; this gives an exact way to track detector loss.",
    "compute": "Use n=3,5,8, one run each. With signed permutations and integer translations, generate the top seven layers below w and the top nine below H by covers. Recover every upward reflection edge in those layers by single-letter deletions, including noncover deletions. Mark zero-defect x with a positive z above by cover reachability, then inspect the full upward star of each marked x in I_w.",
    "progress_signal": "For each marked x, distinguish old positive neighbors removed from I_w from those that survive but become regular. A witness requires no positive neighbor in the new star, including neighbors that were regular in I_H. Certify it with x,z,w and the exact upward counts in I_w, not just the comparison with H."
  }
]

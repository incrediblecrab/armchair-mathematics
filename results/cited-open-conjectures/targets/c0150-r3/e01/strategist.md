[
  {
    "idea": "Search every tree on 18 and 19 vertices, the first two orders beyond the paper's verified range.",
    "why": "At order 18, the 385 power-sum basis elements specialize into a space of dimension at most 154 after clearing denominators. This leaves room for a collision without implying that two trees realize one.",
    "compute": "Enumerate the 123867 and 317955 unlabeled trees, respectively. Define L(z^k)=1/(1-q^k) for k≥1, extended linearly. For a rooted tree compute F_v(z)=z·∏_w(L(F_w)-F_w(z)) over children w. At z=q^c this counts colorings conditioned on v having color c, so S_T=ps(X_T)=L(F_root). Bucket S_T at q=3 modulo 998244353 and retest ties at q=9. For survivors compute N_T=D_n·S_T over the integers, with D_n=∏_{j=1}^n(1-q^j). Indeed, edge inclusion-exclusion gives S_T=Σ_{A⊆E}(-1)^|A|/∏_C(1-q^|C|), over components C of (V,A). Each denominator divides D_n and has degree n, so deg N_T≤n(n-1)/2.",
    "progress_signal": "Singleton buckets rigorously exclude collisions at that order. For a surviving pair, report two edge lists, distinct canonical unrooted tree encodings, and the identical full numerator coefficient vectors. Modular agreement alone is not a certificate."
  },
  {
    "idea": "Test caterpillars whose spines agree on the composition of every interval in aggregate, but not on the order of those intervals.",
    "why": "Write W(u,v)=u v₁ u v₂ … vₖ u for binary words u,v. Reversing v preserves the multiset of (number of zeros, number of ones) over all substrings of W: it replaces one factor of the prefix-count polynomial by its reciprocal up to a monomial. If the bits encode pendant-leaf counts, the edge inclusion-exclusion terms with zero or one contiguous run of selected spine edges therefore agree in aggregate, even allowing arbitrary pendant edges. Only selections with separated runs can distinguish the trees.",
    "compute": "Start with u=v=01: the spine words are 01001101 and 01101001. Attaching one leaf at each 0 and two at each 1 gives two 20-vertex trees. Scan |u|=2..3, |v|=2..4 and leaf counts 1≤a<b≤3, skipping equal or reversed spine words. For leaf counts ℓ_i, set h=1/(1-q), F₁=z(h-z)^ℓ₁ and F_i=z(h-z)^ℓ_i·(L(F_{i-1})-F_{i-1}). Compare L(F_last) using the modular screens above, then compute the full N_T for any tie.",
    "progress_signal": "A full numerator match gives an explicit certificate indexed by (u,v,a,b). Nonisomorphism follows from the spine words not being reversals: deleting all leaves recovers the path and its attachment counts."
  },
  {
    "idea": "Keep both halves of a 22-vertex tree fixed and change only the endpoints of the edge joining them.",
    "why": "Joining vertex a of A to vertex b of B gives S_T=S_A·S_B-L(F_a F_b), where F_a and F_b are the root-color polynomials of the two halves. The subtracted term counts precisely the forbidden equal-color assignments. Thus two attachments need only agree on one scalar pairing, not on their rooted polynomials.",
    "compute": "Use all 235 unrooted 11-vertex trees and their 1842 rooted isomorphism types. Enumerate the 1697403 unordered pairs of rooted types. Within each fixed unordered pair of unrooted halves, bucket attachments by L(F_a F_b) at the two modular evaluations. Cache L(z^i F_b) for i=1..11 so each pairing takes an 11-term dot product. Recompute any tie over Q(q) and form N_T at n=22.",
    "progress_signal": "Distinct unordered rooted-half pairs certify nonisomorphism because an edge splitting a tree into equal halves is unique. Report the two half edge lists, both endpoint choices, and the common exact numerator. No ties excludes all such fixed-half reattachments at order 22, not all 22-vertex collisions."
  }
]

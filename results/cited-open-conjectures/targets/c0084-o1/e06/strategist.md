[
  {
    "idea": "Split the two known affine G₂ detectors by changing one braid. Take J=∅ and change (m₀₁,m₁₂,m₀₂) from (3,6,2) to (6,6,2), starting with w=102102121 and x=212.",
    "why": "The new group maps onto the old one, but 010 and 101 are now distinct. Different reduced expressions for the same old top can therefore give different new intervals. The old cover detector 0212 and noncover detector 121212 need not both survive under a particular lift.",
    "compute": "Enumerate all distinct lifts of reduced expressions for the seed top, then for all old tops of length ≤13 with a corank-six zero start needing detection. In each lifted interval test every length-preserving lift of that start. Reverse all single-letter deletions from one reduced word per vertex, reducing the result even when length drops by more than one. This gives the full upward star U(v) and q(v)=|U(v)|+ℓ(v)−ℓ(w).",
    "progress_signal": "Count lifts with q(x)=0 and a positive point above x, separating positive neighbors that project to old detectors from all other positive neighbors. Only a zero in both counts is a hit; retain the lifted words w,x,z, q(z), and the complete neighbor-degree list at x."
  },
  {
    "idea": "Look for a defect caused by long palindrome insertions in the universal rank-three Weyl group (∞,∞,∞), with J=∅ and nonpalindromic tops.",
    "why": "Here reduced words are unique. An upward reflection edge inserts a contiguous odd palindrome into a gap of the lower word, leaving the result reduced. A positive vertex z two ranks above x cannot itself detect x by parity. The specific hypothesis is that long insertions make z positive even though its covers alone do not exceed its corank.",
    "compute": "Enumerate nonpalindromic reduced tops of length ≤14 up to letter relabeling and reversal. Bruhat comparison is the subsequence test. Build all reflection edges by deleting one letter at the upper endpoint and cancelling equal adjacent pairs. Select z with |U(z)|>ℓ(w)−ℓ(z) but at most ℓ(w)−ℓ(z) upper covers; test every zero-defect x≤z with ℓ(x)=ℓ(z)−2.",
    "progress_signal": "For each selected x, count positive neighbors separately for one-letter and longer insertions. The (0,0) bin gives a witness; report w,x,z, their degrees, and every upward neighbor of x with its degree. An empty bin with nonzero candidate count tests this mechanism rather than merely bounding word length."
  },
  {
    "idea": "Test spherical tops at the special vertex of affine B₃. Unlike the punctured quotient ideals in the log, these are full signed-permutation weight polytopes on the even-sum lattice.",
    "why": "Axis reflections move by 2eᵢ, whereas diagonal reflections move by eᵢ±eⱼ. At intersecting facets, parity can shorten an axis chord without shortening a diagonal chord. The question is whether a positive point can then lie above a zero start but off every positive upward chord through it.",
    "compute": "Take J of finite type B₃ and all integral dominant λ with 7≥λ₁≥λ₂≥λ₃≥0 and even sum. The quotient top is −λ. Enumerate even-sum η whose k largest absolute coordinates sum to at most λ₁+⋯+λₖ for k=1,2,3. Count all other lattice points on the nine root lines through η and subtract D=5λ₁+3λ₂+λ₃ to get its defect. Orient edges by minimal coset length L(η)=Σ_{α∈B₃⁺}(|α·η|−1_{α·η>0}); propagate positivity downward to find starts with a positive point above.",
    "progress_signal": "Among those zero starts, record the minimum number of positive upward chord endpoints. If zero occurs, give λ, the start, an upward path to a positive point, and the nine line lists with endpoint defects. Lemma 6.1 adds nine to both degree and top length, so this certifies the corrected maximal-representative statement directly."
  }
]

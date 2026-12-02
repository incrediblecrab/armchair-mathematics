{
  "action": "extremes",
  "reason": "The proportional right shoulder is the flattest tested region, and its peak lies above n/2, where the occupation formula gives exact permutation counts. This makes it possible to test depths growing like log₂ n far beyond n = 1280 without constructing whole rows.",
  "hypothesis": {
    "idea": "Test whether the shoulder prediction q_k^(j) ≈ exp(−(2^j/n)[2/c + 1/(1−c)]), for k ≈ cn, breaks down before the ratios contract. The predicted maximum is at c = 2−√2; a failure need not occur exactly at that maximum.",
    "why": "The prediction assumes neighboring ratios vary smoothly. The exact update also contains the factor (1−q_{k−1})(1−q_{k+1})/(1−q_k)², which can amplify a local irregularity when q_k is near one. Testing every intermediate depth distinguishes that instability from an ordinary shift of the peak.",
    "compute": "For k > n/2 use P_{n,k} = (n!)² Σ_{r=0}^{n−k} (−1)^r binom(2k+2r−1,r)/[(n−k−r)!(k+r)!²]. Normalize by the first term before forming ratios. Successive absolute terms have ratio at most 2(n−k)/[k(r+1)], so alternating truncations give rigorous, inexpensive intervals. Test sizes around n = (3+2√2)2^d/log(8/3), the predicted depth-d certification boundary, with increasing d. Scan both sides of the shoulder peak and propagate full ratio stencils from depth zero through d+2 with adaptive precision. If an interval crosses one, tighten it; if it lies strictly above one, recompute the finite count stencil and report the exact negative L-iterate. Positive sampled stencils are evidence only, not whole-row certificates."
  }
}

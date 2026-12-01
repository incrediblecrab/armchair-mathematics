{
  "action": "deepen",
  "reason": "The binary fiber cuts share exact root separators at fixed rank. Pivot to paving matroids, where one can vary hyperplane sizes independently at fixed rank and every integer mixture in the proposed search corresponds to an explicit matroid.",
  "hypothesis": {
    "idea": "Mix two hyperplane sizes in a rank-r paving matroid. The promising pair is not the one with the closest roots, but one whose two pure-size Γ polynomials lack a common interlacer.",
    "why": "A size-h block replaces exactly binom(h,r−1) uniform hyperplanes with one hyperplane. Lower flats are unchanged, and a flag visits at most one hyperplane, so Γ is affine in the block counts. This makes it possible to locate a root collision along a whole parameter interval without sampling it blindly.",
    "compute": "Take E=D×F_q for prime q and D={0,…,k−1}, with r≤k≤q. Use the N=q^(r−1) graphs of polynomials of degree ≤r−2. Independently omit each graph or trim it to its first h abscissae, r≤h≤k. Distinct blocks meet in at most r−2 points, so these blocks and all uncovered (r−1)-sets are the hyperplanes of a rank-r paving matroid. Starting at ranks 7–20, compute Γ for each pure size and for omission by flag counts. For pairs without a certified common interlacer, isolate discriminant parameters of (1−p)Γ_a+pΓ_b and use Sturm counts on the resulting intervals. Test attainable p=m/N, including attainable boundary values. A failure gives an explicit object: assign the first m polynomials in coefficient-lexicographic order to type b and the rest to a. Recompute by K⁻¹V and certify the root defect exactly. Common separators instead certify every mixture at that (r,k,q)."
  }
}

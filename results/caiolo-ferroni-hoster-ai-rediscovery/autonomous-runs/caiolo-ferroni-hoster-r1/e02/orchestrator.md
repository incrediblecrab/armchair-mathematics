{
  "action": "deepen",
  "reason": "Test connected paving matroids with two hyperplane sizes. This includes the untested sparse-paving direction but adds a second way to change the polynomial. Every parameter tested below has an explicit matroid witness.",
  "hypothesis": {
    "idea": "A large hyperplane together with many circuit-hyperplanes may destroy real-rootedness in rank at least 9, even if neither change alone does.",
    "why": "On E={0,...,n-1}, take B={0,...,h-1}, with r≤h<n. Among r-subsets S satisfying |S∩B|≤r−2, choose the largest class with fixed element-sum modulo n (least residue breaks ties). Take its first c members lexicographically. Two members cannot share r−1 elements, since exchanging one label changes the residue. Thus B and the selected sets are valid paving hyperplanes; the remaining hyperplanes are the uncovered (r−1)-subsets. Omitting B gives the sparse-paving control.",
    "compute": "Sweep r,n,h, varying c from zero to the class size. The exact polynomial is H*_{U_{r,n}}+Δ_h+cΔ_r. To compute Δ_m, put A_uv=(−1)^d(1+x+⋯+x^d) for rank gap d, and let b_m be the bottom-to-top entry of A⁻¹ on U_{r−1,m}. Then Δ_m=b_m−binom(m,r−1)b_{r−1}: from H*=A⁻¹Z(−x), eliminating the top entry of A⁻¹ leaves coefficient 1 on each hyperplane entry. Test the gamma polynomials at the two feasible c endpoints for common interlacing; if present, it certifies the whole segment. Otherwise use the discriminant in c to target integer counts rather than enumerating them. For any failure, report r,n,h,c and the residue, recompute H* independently from the flats, and certify that its square-free part has fewer real roots than its degree by exact Sturm count."
  }
}

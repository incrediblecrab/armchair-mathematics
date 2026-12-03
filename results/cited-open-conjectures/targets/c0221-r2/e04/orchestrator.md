{
  "action": "deepen",
  "reason": "The 1,320 four-distinct-residue tests all had b<m. At b=4 and m=3, a column with residue zero and k_j=1 has total degree 3, so it cannot carry all four second-row exponents. This tests a cutoff the large-m search did not reach.",
  "hypothesis": {
    "idea": "Test whether this cutoff causes a formal-q rank increase for G(3,4), residues (0,0,1,2), at bidegrees (11,4) and (14,4), separately in the two eigenspaces of the swap of the zero-residue columns.",
    "why": "An exact diagonal rescaling makes every order-3 equation independent of q. The search can therefore isolate whether the order-6 equations impose an extra constraint on a fixed kernel, rather than recomputing the whole stack at each q.",
    "compute": "Write F_k=g(k)H_k with g(k)=∏_j∏_{t=0}^{k_j-1}(1+q(r_j+3t))^{-1}. Dividing each output equation by g(a) gives coefficient 1 for s=1 and 1/(1+q(r_j+3a_j+3)) for s=2. In each swap block compute the exact classical rank R using orders 3,6,9,12. For positive classical nullity, screen orders 3,6 at q=1 modulo 65537 on the fixed order-3 kernel. Verify any excess rank by giving reproducible row and column indices and a nonzero (R+1)-minor residue in the original swap-block stack. If ranks agree at q=1, do not infer formal equality without a lift or symbolic rank bound."
  }
}

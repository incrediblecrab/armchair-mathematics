[
  {
    "idea": "Test a growing upper deficit: d=m+n−h with m comparable to h² and n=m or m+1.",
    "why": "Writing B_t(s)=A(s,s−t), the leading hook-length term is s^(2t)/t!. It predicts a diagonal relative surplus of only h/m². Yet the falling-factorial corrections to individual terms can be order one when h²/m is order one. This tests cancellation across the whole convolution, rather than a fixed-defect ray or one negative split.",
    "compute": "Take h in {16,20,24,28,32}, m in {h²/2,h²,2h²}, and n in {m,m+1}. Compute B_t(s) for 0≤t≤h by summing squared hook-length dimensions of (s−t,μ) over μ partitioning t. For each case compute the exact integer D as the sum over t of B_t(m−1)B_(h−t)(n+1)−B_t(m)B_(h−t)(n). No partitions larger than 32 need enumeration.",
    "progress_signal": "With R=[x^d]P_mP_n, track the exact ratio m²D/((n−m+1)hR). The leading model predicts a value near 1; a fall toward zero identifies a scale worth extending. Only a negative integer D certifies failure."
  },
  {
    "idea": "Look on the lower shoulder where extending a permutation has about even odds of increasing its LIS, but deleting its last entry rarely shortens it.",
    "why": "Moving one entry of size from the short factor to the long factor can drain probability from total degree d. On a steep lower shoulder, there is little mass at d−1 to replace it. The decisive question is whether downward moves from d+1 compensate. This targets a transition in insertion probabilities, not a jump in the mode of P_s.",
    "compute": "Use the reported rows through 129. Write u_k(s)=Σ_{i≤k}A(s,i) and G_s(k)=(s+1)u_k(s)−u_k(s+1). Exactly G_s(k) extensions go from width k to k+1, so p_s(k)=G_s(k)/((s+1)A(s,k)) is the conditional up probability; G_(s−1)(k−1)/A(s,k) is the conditional deletion-down probability. For 64≤m≤108 and n−m in {1,5,11,19}, let k_s minimize |p_s(k)−1/2| over supported widths, taking the smaller index on ties. Test every d=k_m+k_n+e for −3≤e≤3 by full integer convolution.",
    "progress_signal": "As an exact diagnostic, weight each width pair (i,j) by A(m,i)A(n,j) and independently delete from the short factor and extend the long one. If W is the weight at d, O the weight leaving d and I the weight entering it, the failure threshold is (O−I)/W>(n+1−m)/(n+1). Report the integer D for any crossing; net outflow alone is not enough."
  },
  {
    "idea": "Test the first appearance of a third or fourth shifted row at a prescribed width, where a rectangular shape must be excluded from a first-row count.",
    "why": "Counting shapes with any shifted row λ_a−a+1=k overcounts A(s,k), which asks for the first row only. Row r cannot contribute before s=r(k+r−1); at that exact size its entire new contribution is the single rectangle (k+r−1)^r. Putting the threshold at n+1 makes this a precisely measurable exclusion in the positive product, absent at size n for that width.",
    "compute": "Take r in {3,4}, every k with 48≤r(k+r−1)≤129, n=r(k+r−1)−1, and m=n−g for g in {2,5,9}. Compute the rectangle dimension F by the hook formula. For each 1≤i≤m−1 set d=i+k and E=A(m−1,i)F², the exact excess from mistakenly retaining that rectangle. Use the complete rows to compute D(m,n;d) for every such i; no general partition enumeration is needed.",
    "progress_signal": "Compare the true margin D with the add-back margin D+E. A case with D<0≤D+E gives both a certificate and a specific exclusion large enough to explain the sign. If D stays positive and E is tiny relative to D throughout, deprioritize this mechanism."
  }
]

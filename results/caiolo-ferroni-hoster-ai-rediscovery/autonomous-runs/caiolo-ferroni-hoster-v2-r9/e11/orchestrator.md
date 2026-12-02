{
  "action": "deepen",
  "reason": "Test unequal affine fibers. The affine-product certificates use the same fiber over every retained point. Pinning some fibers to zero breaks that symmetry, but exact flat counts still require enumerating subspaces only in the base, not in the growing fiber.",
  "hypothesis": {
    "idea": "Choose disjoint sets A,B of homogeneous affine points (1,s) spanning F_q^h together, with A nonempty. Represent the matroid by (a,v) for a in A and every v in F_q^k, and (b,0) for b in B. Test truncations as well as the full matroid.",
    "why": "A flat over a base subspace U sees every point of A in U, but sees pinned points only in a smaller subspace K. Thus moving pinned points onto or off secants of A changes flag counts that the equal-fiber search could not vary.",
    "compute": "Encode an ambient subspace by its projection U, vertical intersection D of dimension d, and kernel K of its graph map U→F_q^k/D. Its rank is dim(U)+d. Retain the type iff dim(U/K)≤k−d, (A∩U)∪(B∩K) spans U, and either d=0 or A∩U is nonempty. Inside it, a retained subtype (U',K',e) with U'≤U, e≤d and K'≤T=U'∩K has multiplicity [d choose e]_q q^((d−e)dim(U'/T)) times the number of injections T/K'→F_q^(d−e): choose the vertical intersection, then lift the restricted graph map. Use these counts in the logged J=W⁻¹ recurrence. Exhaust colorings (full, pinned, absent) of AG(3,2) and AG(2,3) up to affine symmetry. Start with truncation ranks 5 and 7: for fixed rank and k at least that rank, proper-type recurrences are independent of k and their total multiplicities are polynomials in q^k, allowing exact isolation of candidate ranges. Require a square-free Sturm root deficit at an actual integer k and rebuild any candidate from the explicit columns."
  }
}

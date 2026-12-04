{
  "action": "deepen",
  "reason": "Test the seven-odd-label stratum in C₃⁷. The completed five-odd case gives a new pruning rule: the third point on the affine line through any two odd labels must be absent from the entire sequence.",
  "hypothesis": {
    "idea": "Seek an avoiding 29-term sequence with eleven pairs and seven distinct singletons, imposing the affine-line rule before the subset-sum tests.",
    "why": "If x and y have odd multiplicity and z=−x−y occurs, replace one copy each of x,y,z by three copies of z. Every selection of 0,1,2,3 replacement terms can be realized in the original with the same length and sum: use nothing, z, x+y, or all three. The replacement leaves exactly five odd labels, so the established five-odd result forces a 15-term zero-sum in the original.",
    "compute": "Translate one singleton to 0. Test the 3,705 rank-seven [11,4] kernels and the rank-six and rank-five kernels obtained by deleting respectively one or two identically zero coordinates from the classified parents. Build six distinct nonzero singleton labels by backtracking. Reject a partial set if the third point through two chosen odd labels is paired or chosen. For each new subset U of the six labels, reject if −ΣU lies in R₁₄₋|U| ∪ R₁₅₋|U|; skip the lookup when its quotient sum modulo the pair span is nonzero. For any survivor, output the 29 terms and independently verify F(15,0)=0 by indexed recurrence."
  }
}

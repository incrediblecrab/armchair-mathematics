{
  "action": "team",
  "reason": "Test three ways the last detector could disappear: a second signed flag constraint, a longer affine interval, or interacting braid relations of lengths four and six. The signed test can cover every top, not just another codimension band.",
  "hypothesis": {
    "idea": "First, search B₈ with J=S−{s₂,s₄}: two independently constrained prefixes may eliminate the sole detecting swap seen in the one-cut family. Second, extend affine A₃ beyond length 14 with J=D_R(w), looking for a positive neighbor whose maximal lift is nonadjacent and has no replacement. Third, test the crystallographic hyperbolic chain m_ab=6, m_bc=4, m_ac=2, where both dihedral parabolics are finite but the ambient group is infinite.",
    "why": "The B₈ quotient has only 2⁴·binom(8,4)·binom(4,2)=6,720 signed flags, exactly the size of the completed E₈ search. The affine search starts from an observed failure of adjacency under maximal lifting. The hyperbolic chain tests a braid interaction absent from the reported rank-three scans.",
    "compute": "Exhaust all tops and starts in the signed quotient. In affine A₃ target top lengths 15–30; in the hyperbolic chain target lengths through 24, prioritizing two-descent tops. For the infinite groups, start with gaps at most 10: q_w(v) is the number of upward reflection edges from v inside [v,w] minus ℓ(w)−ℓ(v), so the gap cutoff does not truncate any degree needed for a tested pair. Propagate positive witnesses before filtering detectors by maximality. For each eligible start lacking a positive maximal cover, check every upward reflection edge, including noncovers. Return a candidate only with explicit x,w,J, a positive witness and its degree, and the complete upward maximal-neighbor list with degrees."
  }
}

{
  "action": "deepen",
  "reason": "The folded affine C₂ example has just one detector, a jump-3 edge. Since length balls in this group grow only quadratically, an exhaustive search can test every cut of that example and every nearby replacement top without assuming the same witness survives.",
  "hypothesis": {
    "idea": "In the group with m_ab=m_bc=4 and m_ac=2, changing the top can remove or neutralize bacbabcb while leaving a defective vertex above the zero-defect start x=abacb.",
    "why": "For a cut lowering the top length by k, x stays at zero exactly when it loses k incident edges. The degree-12 witness abacbab stays positive if it loses at most k; the degree-12 detector bacbabcb, if retained and eligible, must lose k+1. These exact counts distinguish a promising cut from one that merely removes the old detector.",
    "compute": "First test every top between abacbab and babcbabcbab at the fixed start. Then exhaust all tops of length at most 32 and all starts in their ideals, without a suffix restriction. Build downward reflection edges by deleting each letter of a reduced word, retaining nonreduced deletion products. For each top, compute degrees in its full ideal. For each zero-defect start x, take K=D_R(x)∩D_R(w) and compare all defective vertices above x with all actual upward reflection endpoints in M_K. For any failure, output reduced words for x,w and a defective witness, K, and the complete eligible endpoint list with degrees."
  }
}

{
  "action": "team",
  "reason": "It suffices to test K = D_R(w), even when x is not K-maximal. Write x = ah with a K-minimal and h in W_K. Projecting each coset to its maximum preserves order and defect, so a positive vertex above x gives one above a w_K. If t a w_K = b w_K is a positive eligible upward neighbor there, then ta = b is K-minimal and tx = bh > ah by length additivity. Moreover, bh has the same right descents in K as ah, so it is still J-maximal. Thus a counterexample survives replacing (J,x) by (K,a w_K).",
  "hypothesis": {
    "idea": "Look for a zero-defect maximum whose positive witnesses are all lost to the maximality filter. Test three settings in parallel: finite F4, B5 and D5 exhaustively; affine C2 and G2 across all tops of length at most 20; and the E6/A5 and E7/D6 root-orbit quotients as close analogues of the E8 near misses.",
    "why": "The finite scan tests branching and multiple bonds without choosing special tops. The affine scan tests interacting long braids absent from the free-product search. The root-orbit scan targets the regime where E8 sometimes retained only one witness.",
    "compute": "For each top, first discard bases with positive defect or a positive quotient cover; quotient covers lift to eligible full Bruhat covers. For each remaining base with positive defect above it, test every upward reflection, not just covers. Certify a hit with reduced words for x, w and a positive z, the full degrees at x and z, and the complete eligible upward neighbor list with full degrees. Count reflections landing at nonmaxima when computing every degree."
  }
}

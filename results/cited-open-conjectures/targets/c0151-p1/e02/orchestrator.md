{
  "action": "deepen",
  "reason": "The join bound extends to arbitrary cuts, giving a new filter: a K₄-free counterexample cannot have an independent set meeting every triangle. Deleting such a set leaves a triangle-free graph, and even making every edge across the cut available in the bound gives √s⁺ ≤ 2n/3.",
  "hypothesis": {
    "idea": "Use the actual edge count across each cut to settle the unrestricted 11-cell circular family, starting with cuts that separate an independent arc from the remaining cells.",
    "why": "For a cut H,F with e crossing edges, let C have diagonal entries √s⁺(H), √s⁺(F) and off-diagonal entries √e. Then √s⁺(G) ≤ ‖C₊‖F. Indeed, in the dual formula √s⁺(G)=max⟨A,X⟩ over PSD X of unit Frobenius norm, the 2×2 matrix of Frobenius norms of the blocks of X is also PSD and has unit norm. Blockwise Cauchy–Schwarz gives the bound. Unlike the deletion test, this retains the contribution of the separated cells without charging twice for every crossing edge.",
    "compute": "Normalize the cell weights to sum to one. For each independent arc I compute the crossing mass e=Σwᵢwⱼ over crossing edges and an upper bound b on √s⁺ of its complement, using triangle-freeness, coloring, or another cut. The exact pass condition is e+(2/3)b ≤ 4/9. Search for weights failing every arc test, then try general two-block cuts on those survivors. A failed upper bound is not a violation: certify any actual crossing with integer weights, an exact clique number, and rational isolation of the positive quotient eigenvalues with multiplicity."
  }
}

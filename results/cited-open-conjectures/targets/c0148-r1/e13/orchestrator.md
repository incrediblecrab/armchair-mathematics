{
  "action": "deepen",
  "reason": "The evidence favors Wilson’s conjecture but does not prove it. Size 16 is the first degree not exhaustively covered. Testing it now leaves the final epoch for independent verification of any witness.",
  "hypothesis": {
    "idea": "Test whether any of the 208 size-16 partitions outside the proved hook and width-at-most-two families has a negative normalized Schur coefficient.",
    "why": "An exhaustive degree sweep tests every dominated Schur target without assuming that a failure must occur near the diagonal, at a resonance, or for small |k|.",
    "compute": "Reconstruct J_mu before specializing, using exact arithmetic or CRT with modulus exceeding twice the size-16 coefficient bound. Set D=sum arm(c), B=sum(leg(c)+1). For 1<=m<=D, divide q^(Bm)J_mu(x;q,q^(-m)) exactly by (q-1)^16 and scan every Schur coefficient. For m>D, apply the fixed-residue and mixed forward-difference certificates. A negative difference is not a witness: report only an explicit (mu,lambda,m,d) with a negative [q^d s_lambda] in the quotient, then verify that integer independently via (2.5) and Vandermonde extraction."
  }
}

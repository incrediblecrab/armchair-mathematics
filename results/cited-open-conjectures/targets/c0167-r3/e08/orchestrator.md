{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. The finite residue was independently exhausted; the remaining question is whether every possible smallest counterexample outside it reaches a valid rejecting leaf.",
  "hypothesis": {
    "idea": "Audit the turn-11 certificate at two points: coverage by its roots and validity of its projection bounds.",
    "why": "Replaying every split verifies coverage inside the listed roots. It does not show that the roots cover all admissible parameters, or that a leaf’s numerical bound applies to every graph in its box.",
    "compute": "Retrieve the forest matching the recorded digest. Independently derive the root domain from n−1≤m<L(t+1), 0<t≤L and n>2L+1, and check exact containment outside the joint residue: n≥11 OR L>57/16. Check the seams at L=10 and 1800. For each distinct projection rule, prove its upper bound on ‖Pw‖² for C=B+(δ/t)wwᵀ and verify outward rounding over the whole box. A gap is not a counterexample; that requires an explicit graph and an exact certificate that λ₂>R−1."
  }
}

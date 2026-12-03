{
  "action": "deepen",
  "reason": "Each of the eight E8 near misses has exactly one positive neighbor. Refining the parabolic lets us lower the top within its fiber and test whether that neighbor loses its defect while a different positive witness survives.",
  "hypothesis": {
    "idea": "Delete the minuscule node from the tested E7 parabolic to obtain J′ of type E6. For each of the eight pairs, test all J′-maximal lifts x′ and w′ projecting to its original endpoints.",
    "why": "Each endpoint has 56 lifts, so the eight cases give at most 25,088 candidate pairs. Lowering w′ changes the ambient interval, not just neighbor eligibility; this can separate the defect of the sole surviving neighbor from that of the witness.",
    "compute": "Build the 13,440-element E8/W(E6) quotient. For each comparable lift pair, compute d_w′(v) by counting all 120 reflections t whose coset tvW(J′) belongs to the quotient ideal. Keep pairs with d_w′(x′) = ℓ(w′) and a positive witness anywhere in [x′,w′]. Test every reflection t with x′ < tx′ ≤ w′ and tx′ itself J′-maximal, not just those projecting to the old survivor. For any failure, return reduced words for the endpoints and witness, their degrees, and the complete eligible-neighbor degree list."
  }
}

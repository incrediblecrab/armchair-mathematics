{
  "action": "deepen",
  "reason": "Search unrestricted colorings at (9,4). The 27-vertex witness already proves R≥28, so either a verified coloring on 28 vertices refutes the conjecture or a certified unrestricted UNSAT result settles this case at equality. The failed insertion searches do not distinguish these outcomes.",
  "hypothesis": {
    "idea": "A 28-vertex avoiding coloring may require coordinated changes to the witness. Use its edge colors as SAT branching hints, not constraints.",
    "why": "Deleting the first vertex of a red alternating path leaves an alternating path starting at the opposite extreme. This gives an exact interval recurrence that handles both reflections without a clause for every nine-subset.",
    "compute": "For i<j, let L_k(i,j) and R_k(i,j) denote red alternating paths on k vertices with extremes i,j, starting at i or j respectively. Set L_2=R_2=red(i,j). For each i<h<j and 3≤k≤9, impose red(i,j) ∧ R_{k−1}(h,j) ⇒ L_k(i,j) and red(i,j) ∧ L_{k−1}(i,h) ⇒ R_k(i,j). Forbid all L_9 and R_9. For each i<j<k<l forbid blue(ij) ∧ blue(jk) ∧ blue(kl) ∧ blue(il). Leave all 378 edge colors free. The one-way implications suffice: every actual path forces its flag, and an avoiding coloring can set exactly the true flags. If SAT, output the edge bits and independently count forbidden copies over all nine- and four-subsets. If UNSAT, retain and check the proof; report a timeout as inconclusive."
  }
}

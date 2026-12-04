{
  "action": "deepen",
  "reason": "At (6,6), an avoiding colouring on 28 vertices would refute the conjecture, and the 27-vertex witness already settles the lower side. The degree bounds force a stronger search restriction than the two previously tested pentagons.",
  "hypothesis": {
    "idea": "Search at (6,6,28) by the exact neighbourhood profiles of a maximum-degree red vertex, without fixing any edges from the 27-vertex witness.",
    "why": "Avoidance requires at least 276 red edges and red degree at most 20, so the total deficit from degree 20 is at most 8. The first degree-20 vertex v is therefore among positions 1–9. Order its 20 red neighbours cyclically starting just after v. The red increasing-path reachability poset has height at most 4 (five path vertices close an MC₆ through v) and width at most 5 (an antichain is a blue clique). By Dilworth it splits into five chains of length four. Thus each path rank occurs five times, and in every prefix rank j occurs at least as often as rank j+1.",
    "compute": "Enumerate the 1,662,804 such rank words and the possible splits with at most eight neighbours before v. Every pair whose ranks do not strictly increase in cyclic order is forced blue. Discard profiles already containing a forced blue AP₆, testing in the original linear order, not the cyclic order. Use the survivors as constraints in an exact search with all remaining edges free. Verify any witness on all increasing six-tuples; claim equality only if all profiles are excluded."
  }
}

{
  "action": "deepen",
  "reason": "Splitting eleven coordinates as 9+2 leaves just one obstruction: a four-set shattered in all four nine-point fibers. A targeted strengthening of the existing nine-point certificate would pay for exactly that obstruction and settle d=6 for every n.",
  "hypothesis": {
    "idea": "For a nine-point antichain H, let b count shattered four-sets X such that no member is contained in X and no member contains [9]\\X. Test the reported nine-point inequality with the additional term +42b on its left, at integer scale 252.",
    "why": "If all four fibers shatter X, then X counts toward b in both singleton-indexed fibers. A member contained in X would be contained in a full-trace witness in the doubleton fiber; a member containing [9]\\X would contain an empty-trace witness in the empty-indexed fiber. The two savings of 42 pay the entire four-set weight of 84. For any proper family of outside patterns, Sauer already gives |P|≤h₀(P)+h₁(P). Thus averaging over 9+2 splits yields the proposed eleven-point inequality: the retained rank totals are 1,10,44,110,165,132.",
    "compute": "Replay the base checks for b=0. For b>0, pin X={1,2,3,4} as a counted set and test exact feasibility of 252|H|+42b−252h₀−224h₁−189h₂−144h₃−84h₄≥1. Branch up to symmetry on the required witnesses A strictly containing X and B strictly contained in [9]\\X; antichainness forces B not contained in A. Require an exact infeasibility certificate or an explicit H with recomputed traces. A positive value refutes only this strengthening, not the conjecture."
  }
}

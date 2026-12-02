{
  "action": "deepen",
  "reason": "It suffices to search one parabolic per top, not one per pair: any counterexample at w lifts to a counterexample for R=D_R(w). This makes it practical to vary the omitted descents beyond the signed-flag family already tested.",
  "hypothesis": {
    "idea": "Search for a zero-defect start among the maximal representatives for the full right descent set of w. Prioritize starts with positivity above but no positive simple-left neighbor; a simple-left survivor cannot be removed by the parabolic filter.",
    "why": "Write x=av with a minimal modulo W_R and v in W_R. Right multiplication by W_R preserves I_w and commutes with every left reflection, so lifting x to a w_R preserves defect. Lifting a positive witness preserves order and defect too. Crucially, if t a w_R=b w_R is a positive upward maximal neighbor, then ta=b and a<b are minimal representatives. Thus tx=bv>av=x has the same positive defect and the same right descents in R as x. It retains every original J⊆R. By contraposition, failure survives the lift.",
    "compute": "Start with all tops w=u w₀ in B8 and D8 with ℓ(u)≤4, without fixing any omitted nodes. Write w=p w_R. For each minimal a≤p compute d_w(a) by counting every reflection t with (ta)^R≤p, where the superscript denotes minimal projection. For each zero start with a positive b≥a in the quotient interval, test simple reflections first, then all reflections: a maximal detector exists exactly when ta is itself minimal, a<ta≤p, and d_w(ta)>ℓ(w). For any failure, output x=a w_R, z=b w_R, and the complete upward maximal-neighbor list with exact degrees."
  }
}

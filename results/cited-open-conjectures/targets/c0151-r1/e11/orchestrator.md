{
  "action": "deepen",
  "reason": "The exact K₄-free proof suggests testing the same method for clique number 4. Degree eight is the first viable target: balanced complete bipartite and four-partite graphs already rule out every lower-degree trace majorant.",
  "hypothesis": {
    "idea": "There is a rational degree-eight polynomial p with p(y)≥max(y,0)² on [−2,3] and tr p(4A/n)≤9 for every K₅-free graph. This would prove (3) for ω=4.",
    "why": "Equality on balanced T₄ forces p(y)=y²(y+1)²h(y), with h(0)≥1, h(3)=1/16 and h′(3)≤−1/32. Balanced T₂ requires 4h(−2)+36h(2)≤9. Let a be the quartic coefficient of h. Interpolation at −2,0,2,3 gives h′(3)=−3h(−2)/40+5h(0)/12−15h(2)/8+23h(3)/15+15a ≥ 7/160+15a. Hence a≤−1/200, excluding degree seven or less.",
    "compute": "First test quartic h against exact spectra of unequal complete multipartite graphs and the recorded weighted cores. Then solve jointly for h and eight-slot flag Gram matrices, enforcing the balanced-T₄ flag vectors as kernel vectors. Certify the interval inequalities by rational sums of squares and replay every residual on unlabeled K₅-free eight-vertex graphs. If the spectral tests alone are infeasible, extract an exact finite obstruction to the majorant rather than treating it as a counterexample to (3)."
  }
}

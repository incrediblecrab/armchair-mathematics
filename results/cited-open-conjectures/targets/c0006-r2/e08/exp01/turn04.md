REPORT:
**No counterexample exists within eight old-edge reversals of this parent.** If an avoiding colouring on 28 vertices exists, its restriction to **every** ordered 24-vertex subset differs from the supplied parent on at least nine of the 276 edges.

The doubled-class seed had 0 red \(\mathrm{MC}_4\) and 12 blue \(\mathrm{AP}_9\). With all 102 edges incident to inserted vertices free, edit bounds 1, 2, 4 and 8 were each UNSAT: first at gaps \((1,8,9,14)\), then with all \(\binom{28}{4}=20{,}475\) placements allowed. The all-placement bound-8 instance used 34,454 forbidden-copy clauses; an independent reverse-unit-propagation check verified 257,605 additions through the empty clause.

CNF SHA-256: `9e5d8ed829dd04a644639f5dab56879de4f2675df5c1790da8619704bd8f685b`  
Checked proof SHA-256: `347301a13b0175e37e38d8524da692866cc9bd547bf6d7a68a066b4b7f6ecce6`

This rules out the proposed repair through radius eight. It does **not** establish \(R_{\mathrm{ord}}(\mathrm{MC}_4,\mathrm{AP}_9)\le 28\) or settle Conjecture 4.13.

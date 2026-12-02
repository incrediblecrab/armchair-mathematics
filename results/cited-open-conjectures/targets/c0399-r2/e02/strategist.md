[
  {
    "idea": "Look for a wall of the coefficient-free A2 ⊗ A5 belt fan across which the red total changes.",
    "why": "The two sides of a wall can differ at several mutations. Homomesy requires the red gains and losses to cancel. An exact line scan tests that cancellation even for chambers too narrow to hit by random sampling.",
    "compute": "Take Γ along A2 and number the 10 vertices row-major. Start at (2,-7,11,19,-31,-5,13,-23,37,43). Vary one coordinate at a time over [-128,128], holding the others fixed. Propagate (2.2) for 9 black-then-white sweeps as piecewise-affine functions of that coordinate, splitting intervals at exact rational zeros of Γ−Δ. Test an interior rational point of every resulting interval and discard any trace with a tie.",
    "progress_signal": "The target is 30 red out of 90. If adjacent generic intervals have different totals, at least one fails. Scale its rational labeling to integers and save the 90 signed differences and the sweep-9 return state."
  },
  {
    "idea": "Test a non-tensor periodic bigraph whose red components have equal Coxeter numbers but different shapes: A5 and D4.",
    "why": "The blue edges couple the path and the fork without identifying them. A change in the red count on the path need not have an evident compensating change on the fork.",
    "compute": "Use red path 1–2–3–4–5 and red star with center c and leaves a,b,d. Use blue edges 1–d, 5–d, 2–c, 4–c, 3–a, 3–b. Color 1,3,5,c black. Verify that the two adjacency matrices commute: the red components have hΓ=6 and the three blue A3 components have hΔ=4, giving 10 sweeps by the GP19 admissible ADE bigraph theorem. In vertex order (1,2,3,4,5,c,a,b,d), test all 512 sign choices on each cyclic shift of (2,3,5,7,11,13,17,19,23).",
    "progress_signal": "Record path and fork subtotals separately, but only their sum tests the conjecture. A returning sweep-10 trace with 90 nonzero differences and a sum other than 54 is a certificate."
  },
  {
    "idea": "Test whether the unique fixed vertex of a diagonal folding of A3 ⊗ A5 wins red exactly four times.",
    "why": "Fold by (i,j) ↦ (4−i,6−j), with Γ along A3. Only (2,3) is fixed. For an orbit-constant labeling, the exact identity 2R_fold = R_cover + F holds, where F counts red wins at (2,3). The predicted totals are 32 downstairs and 60 upstairs, so F ≠ 4 would force a counterexample without assuming either prediction.",
    "compute": "Make (2,3) black. Its first comparison is twice the difference between the orbit labels at (1,3) and (2,2). For 2,000 seeded integer choices of m and the six other orbit labels, run paired trials with those two labels set to (m−1,m) and (m+1,m). Run all 10 sweeps on the cover, discard ties, and count both individual red vertices and red orbits. For a standalone quotient replay, each input weight from orbit I to vertex v is the number of v's neighbors of that direction in I.",
    "progress_signal": "Flag F ≠ 4 or either total missing its target. Identify which graph fails by direct replay; retain its integer labeling, all signed differences, and the sweep-10 return, even if the folded state returns earlier."
  }
]

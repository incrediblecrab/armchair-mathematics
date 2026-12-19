REPORT:
No counterexample occurs in this family. All **1,926,221 labeled sequences** of zero through four steps admit a valid 4-coloring after the terminal two-arc step, for every optional band-guard mask. This rules out the proposed construction, not a counterexample to Conjecture 1.4 elsewhere.

The calibration accepted exactly **24 of 120** labeled wheel words: precisely \((a,b,c,b,c)\) with \(a,b,c\) distinct. Later rims were not restricted to these words. After symmetry and subset pruning, the search retained **5, 35, 85, and 169** new tables at depths 1–4. Every retained table admitted a terminal extension in **all five rotations**. Some rotations had only one certified rim word up to color permutation, but none had zero.

The guard certificate covers every mask without assuming guards can only help: each witness makes all ten band faces rainbow and passes the neighborhood tests **without counting optional guards**. Any selected guard can then take its face’s missing color and sees three colors itself. Intermediate arc tips were tested only when leaving the rim or at termination, so no final degree-three constraint was imposed prematurely.

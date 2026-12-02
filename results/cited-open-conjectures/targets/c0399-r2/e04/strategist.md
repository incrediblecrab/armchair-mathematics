[
  {
    "idea": "Test whether disconnected systems with a common red Coxeter number but different blue Coxeter numbers are admissible: take (A2 ⊗ A1) ⊔ (A2 ⊗ A2).",
    "why": "Every red component is A2, so hΓ = 3 and n = 6. The two tensor periods are 5 and 6 sweeps. Their least common period is 30, so this is not the first-return shortcut rejected in the log.",
    "compute": "On A2 ⊗ A1 start at (black; white) = (1; 3). The five sweep counts are (2,0,2,1,1). On the square start at (black pair; white pair) = (1,2; 3,5), ordering the white pair by its red matching to the black pair. The two gaps in each batch are opposites: their magnitudes are 2 at black and 1 at white. Thus every sweep has two reds. The square swaps both pairs after three sweeps and returns after six; direct iteration gives component orbit lengths 5 and 6.",
    "progress_signal": "The minimum absolute gap is 1 and the 30-sweep total is 6·6 + 5·12 = 96, not 3·6 = 18. This is a counterexample if Chin admits this direct sum with a single global counting period. If connectedness or common Coxeter numbers in both directions are required, it is excluded; that scope check is decisive."
  },
  {
    "idea": "Look for labeled Y-seed monodromy invisible to the coefficient-free T-system on A5 ⊗ D4.",
    "why": "Both Coxeter numbers are 6, but the factors are nonisomorphic. B has nullity four and a positive kernel vector from the common Perron eigenvalue √3. Consequently im(Bᵀ) misses the entire strictly negative orthant used to calibrate the proof: return on T-data alone cannot certify that step.",
    "compute": "Mutate [B; I₍₂₀₎] for 12 sweeps and compare the final C-matrix with I, without relabeling. Independently evaluate the rational Y-mutations modulo 1009 on a seed outside the T-image: certify this by finding an integer k in ker(B) with product(yᵢ^kᵢ) ≠ 1, and discard evaluations with zero denominators. Separately replay (2.2) on integer T-labelings, recording all 240 signed gaps.",
    "progress_signal": "An off-image nonreturn identifies a failure of the seed-periodicity argument, not a counterexample. Only a T-labeling with 240 nonzero gaps and a red total different from 120 refutes the conjecture here. Exact labeled C-return rules out the proposed monodromy via the seed-periodicity criterion."
  },
  {
    "idea": "Test the two-prime unweighting step on B2 ⊗ G2, where it predicts four separate vertex quotas.",
    "why": "Fold A3 ⊗ D4 independently by the end swap and leaf triality. The quotient has period 10 sweeps and symmetrizer d = (1,3,2,6). For q = 1,2,3,6, the proposed rescalings uᵢ = gcd(q,dᵢ) give four linearly independent weight vectors (uᵢ²/dᵢ). Thus the argument predicts rᵢ = 4 at every vertex, not merely 16 reds overall.",
    "compute": "Use Γ = [[0,2],[1,0]] ⊗ I₂ and Δ = I₂ ⊗ [[0,3],[1,0]], with checkerboard colors. Encode the 40 comparisons of (2.2) in exact rational linear arithmetic with Boolean branch choices. Require every signed gap to be ≥ 1 or ≤ −1; homogeneity makes this lossless. Query first for total reds ≠ 16, then for any rᵢ ≠ 4. Clear denominators and replay any witness.",
    "progress_signal": "A total mismatch is a connected, coefficient-free counterexample. A vertex mismatch with total 16 challenges the unweighting argument only. Infeasibility of the vertex-mismatch query verifies the stronger prediction in every generic chamber of this mixed-prime example and favors truth in the connected setting."
  }
]

{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. The known double-insertion failure concerns a pencil, not a row. A sharper test is whether the contributions to an actual row after double insertion have a common interlacer.",
  "hypothesis": {
    "idea": "For a reachable prefix M, the nonzero contributions from predecessor rows i−1, i and i+1 to row i of (M,2) have a common interlacer. If so, their sum is real-rooted.",
    "why": "Appending two copies changes the exponent of x by only −2, 0 or 2. This gives a three-term test at the exact coefficient extraction in the conjecture, without requiring the output pencil to be stable.",
    "compute": "Write F=ΣF_k by predecessor row. With g=(yz,zx,xy), use B₂F=Σ_c c(Σ_{d≠c}d²)∂_cF + (1/2)Σ_{c,d}g_cg_d∂_{cd}F. Apply it separately to F_{i−1}, F_i and F_{i+1}, strip the parity prefactor, and extract the three row contributions. Test all rows for prefixes through N=17, then the eight large prefixes previously tested only by their row sums. Use exact root ordering, allowing ties and degree drops. At the first interlacing failure, Sturm-count the unweighted sum: only a deficit of real roots in its squarefree part is a counterexample."
  }
}

{
  "action": "extremes",
  "reason": "The formal-array search was restricted to orders allowed by the map genus bound. Removing that restriction lets us test whether an interior winner is compatible with distance-regularity constraints at diameters 5–7, a range that includes all three known endpoint drops.",
  "hypothesis": {
    "idea": "For diameters 5–7, valency at most 24, and order at most 8192, standard intersection-array feasibility conditions already exclude a strict interior winner.",
    "why": "These bounds include the three Golay examples as controls. A surviving array would give a specific realization problem rather than another family to search blindly.",
    "compute": "Enumerate arrays in the box using monotonicity of b_i and c_i, integral layer sizes, nonnegative integral intersection numbers, integral eigenvalue multiplicities, and Krein nonnegativity. Isolate θ₁ exactly and test both endpoint inequalities at the same interior index. At d=5 these are simply 9S₄>16S₃ and 9S₅>25S₃. Verify that the sieve retains all three Golay controls. For any strict survivor, seek an explicit graph and verify its array; a feasible array alone is not a counterexample."
  }
}

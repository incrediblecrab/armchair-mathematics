{
  "action": "synth",
  "direction": "bound",
  "reason": "Turn 19 and the specialization argument together could reduce P to one explicit lower-bound target, but neither their composition nor the full dependency chain has passed a clean build. Check that reduction before pursuing hardness.",
  "hypothesis": {
    "idea": "P is equivalent to the universal family U lying outside VP over the algebraic closure of ℚ and over the algebraic closure of 𝔽_p for every prime p.",
    "why": "If a field collapses, U has one VP exponent there. Each Uₙ is defined over the prime field, so its circuit can specialize to the prime field’s algebraic closure without increasing the gate count. The same exponent then works for every n. Conversely, if U is in VP over any listed closure, universality gives a collapsing field.",
    "compute": "Recover U and its dependencies from turn 19 in a file independent of l06–l11. Compile U_mem_VNP and U_vp_iff_eq, prove that mapping coefficients from the prime field gives the required instance of U at each index, and apply same-budget specialization. Clean-build the resulting equivalence and run #print axioms on it. This verifies a reduction, not either answer theorem."
  }
}

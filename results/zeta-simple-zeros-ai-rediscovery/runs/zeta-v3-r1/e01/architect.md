{
  "direction": "bound",
  "overview": "Take κ = 0. For every ε > 0, the defining inequality holds at every T, not just eventually. This establishes no positive lower bound.",
  "lemmas": [
    {
      "name": "density_of_nonpos",
      "lean_statement": "theorem density_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) : SimpleCriticalLowerDensityAtLeast κ := by\n  intro ε hε\n  apply Filter.Eventually.of_forall\n  intro T\n  have hmul : (κ - ε) * (zeroCount T : ℝ) ≤ 0 :=\n    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hκ.trans hε.le)) (Nat.cast_nonneg _)\n  exact hmul.trans (Nat.cast_nonneg _)",
      "informal_proof": "Since κ ≤ 0 < ε, the coefficient κ − ε is nonpositive. Multiplying by the nonnegative total count gives a value at most zero, hence at most the nonnegative simple critical count.",
      "hardest": true
    },
    {
      "name": "answer",
      "lean_statement": "theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ := by\n  exact density_of_nonpos (le_of_eq hκ)",
      "informal_proof": "The equality κ = 0 supplies the hypothesis κ ≤ 0.",
      "hardest": false
    }
  ]
}

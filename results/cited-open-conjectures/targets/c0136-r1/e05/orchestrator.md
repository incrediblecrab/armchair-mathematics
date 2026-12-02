{
  "action": "deepen",
  "reason": "At (50,5), two members of the same family attain the predicted exponent 25. Only 111 admissible indices remain untested, and the existing KdV recurrence can test them without enumerating partitions.",
  "hypothesis": {
    "idea": "Some A_m = ⟨τ₂^m τ_(148−m)⟩₅₀ with 36 ≤ m ≤ 146 has denominator divisible by 5²⁶.",
    "why": "Every index in this range is admissible: 148−m ≥ 2 and m + (148−m−1) = 147 = 3g−3. Since ν₅(T₁₀₀) = 31, excess is equivalent to 5³¹A_m being nonzero modulo 5⁶.",
    "compute": "Continue the exact KdV recurrence through m=146 and test 5³¹A_m modulo 5⁶ at each index. For the first nonzero residue, give m, the reduced fraction A_m, and its denominator valuation. If all residues vanish, record that the maximum denominator exponent in this family is exactly 25, without inferring an upper bound for D₅₀."
  }
}

{
  "action": "deepen",
  "reason": "At (g,p)=(21,7), the established bounds leave only exponents 7 and 8. Testing individual profiles avoids the cancellation in the seven-mark specialization and can settle the pair in either direction.",
  "hypothesis": {
    "idea": "If an exponent-8 witness exists at genus 21, one exists with every exponent a_i at least 3. This reduces the search to 134647 partitions of 60 with no part 1.",
    "why": "Apply DVV at a τ₂ insertion. Its divisor is 5!!=15, a 7-adic unit, and every same-genus merge has fewer marks. The genus-20 term and positive-genus split products have denominator exponent at most 7 by the paper’s lower-genus bounds and string/dilaton reduction; genus-zero splits vanish by dimension. Thus a witness with the fewest marks cannot contain τ₂.",
    "compute": "For each partition λ of 60 into parts at least 2, set a_i=λ_i+1 and compute 7⁸⟨∏τ_{a_i}⟩₂₁ mod 7 by memoized exact DVV, retaining labeled multiplicities and reducing only after division. For the first nonzero residue, report the profile and reduced rational integral as the certificate. If all residues vanish, the τ₂ reduction and the established lower bound prove ν₇(D₂₁)=7."
  }
}

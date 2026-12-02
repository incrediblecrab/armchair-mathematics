[
  {
    "idea": "Separating-term excess: test I = ⟨τ₂¹² τ₄ τ₅₂⟩₂₃ at p = 5, where the conjectured exponent is 11.",
    "why": "Applying DVV at a τ₂ gives the grouped splitting term (11/15)AB, with A = ⟨τ₀ τ₂ τ₄⟩₂ and B = ⟨τ₀ τ₂¹⁰ τ₅₂⟩₂₁. String gives A = 11/1440. For B, string gives the logged genus-21 witness plus 10 times a descendant of denominator exponent at most 10. Thus 5A ≡ 2 and 5¹⁰B ≡ 1 mod 5: this particular term has exponent exactly 12. The question is whether the other terms cancel it.",
    "compute": "Evaluate the full I by memoized exact DVV, eliminating small marks first. Reduce 5¹³I modulo 25; it is 5-integral by the Minkowski bound.",
    "progress_signal": "A nonzero residue certifies an excess: exponent 13 if the residue is a unit, 12 otherwise. Zero rules out this tuple despite its explicit exponent-12 splitting term."
  },
  {
    "idea": "Double-factorial excess: test J = ⟨τ₁₂ τ₅₀ τ₂¹²⟩₂₅ at p = 5, where the conjectured exponent is 12.",
    "why": "In DVV at τ₁₂, merging with τ₅₀ gives C·W, where W = ⟨τ₆₁ τ₂¹²⟩₂₅ and C = 123!!/(99!!·25!!). The quotient 123!!/99!! contains only two multiples of 5, namely 105 and 115, whereas ν₅(25!!) = 4. Thus ν₅(C) = −2. If W follows the logged witness pattern, this single merge reaches the Minkowski ceiling of 14 without a genus split.",
    "compute": "Evaluate W and J exactly by DVV with a shared cache. Report ν₅(W) and 5¹⁴J modulo 25; computing both distinguishes failure of the witness pattern from cancellation of the merge.",
    "progress_signal": "A nonzero residue for J certifies exponent 13 or 14. A valuation below −12 for W is independently a counterexample; a large denominator in C·W alone is not."
  },
  {
    "idea": "Plateau-end deficit: test whether ν₁₃(D₂₃) = 2 rather than 3.",
    "why": "This is a binary test: Liu–Xu's three-point lower bound gives at least 2, and ν₁₃(T₄₆) = 3. No two-point witness can settle it in favor of 3: in Dijkgraaf's formula, ν₁₃((2k+1)!(23−k)!/k!) ≤ 2 for every 0 ≤ k ≤ 23.",
    "compute": "Scan the 2,323,520 partitions (aᵢ−1) of 66 using normalized DVV. For each integral I put H = 24²³·23!·∏(2aᵢ+1)!!, h = ν₁₃(H), and N = HI. Test whether 13^max(0,h−2) divides N. One fixed modulus 13¹² suffices: each odd double factorial contributes at most floor((aᵢ−1)/5), so h ≤ 1 + floor(66/5) = 14.",
    "progress_signal": "If every test passes, the exhaustive divisibility certificate and the lower bound prove exponent 2, a counterexample. Stop at the first failed test otherwise: that tuple has exponent exactly 3 and settles the pair in favor of the conjecture."
  }
]

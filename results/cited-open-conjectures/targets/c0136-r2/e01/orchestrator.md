{
  "action": "extremes",
  "reason": "Start with p=5 and g=10: five genus-two tails can be cyclically permuted, so a stable curve can have an extra factor of 5 in its automorphism order beyond the conjectured 5^5. That is a reason to test this genus, not a certificate about a psi integral.",
  "hypothesis": {
    "idea": "Test whether ν₅(D₁₀) differs from 5, while checking smaller genera for an earlier failure.",
    "why": "The dimension constraint gives ∑(aᵢ−1)=3g−3. At g=10 there are only 3,010 unordered partitions of 27, so an exhaustive computation can detect a discrepancy in either direction without guessing which descendant realizes the maximum.",
    "compute": "For g=2 through 10, enumerate every partition λ of 3g−3 and compute ⟨∏ᵢτ_{λᵢ+1}⟩_g by memoized exact DVV recursion with string and dilaton reductions. Factor the reduced denominators and compare their primewise maxima with the prediction for every p≥5, including any unexpected prime. For an excess, retain the exponent tuple and reduced fraction; for a deficit, retain the complete denominator lcm and a reproducible enumeration."
  }
}

{
  "action": "team",
  "reason": "The exact results favor the conjecture. Two reduced searches can now decide new cases, while a third tests a KdV coefficient divisible by 11² at the first prime-power threshold for 11.",
  "hypothesis": {
    "idea": "Test (22,5) and (24,7) exhaustively for excess, and test a 78-tuple family at (55,11).",
    "why": "The established lower-genus bounds license the minimum-mark reductions at (22,5) and (24,7). At genus 55 with 12 marks, the KdV multiplier is 2·55+12−1=121. This makes an extra denominator factor plausible, but only the complete integral can certify it.",
    "compute": "At (22,5), scan partitions of 63 of length n≡2 mod 5, retaining parts 1; seek valuation ≤−12. At (24,7), scan partitions of 69 with parts ≥2 and lengths 2,9,16,23,30; seek valuation ≤−9. If a scan excludes excess, find an equality witness separately. At (55,11), compute ⟨τ₅^(11−r−s) τ₆^r τ₇^s τ_(119−r−2s)⟩₅₅ for r,s≥0 and r+s≤11; every tuple has 12 marks and degree 174. Seek valuation ≤−12. Recompute any hit as an exact reduced fraction."
  }
}

{
  "action": "extremes",
  "reason": "Test a regime not covered by the multilinear case: every witness variable may repeat somewhere, but no monomial repeats more than k distinct witness variables. A polynomial simulation for fixed k would give a necessary condition on every verifier of a separating family.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Over `ZMod 2`, define Lᵢq = (1−t)q[yᵢ:=0] + t q[yᵢ:=1] and Dᵢq = q[yᵢ:=t], leaving the shared t untouched. Expand ∏ᵢ Lᵢ as ∏ᵢ(Dᵢ + (Lᵢ−Dᵢ)).",
    "why": "Lᵢ−Dᵢ kills every monomial whose yᵢ-exponent is 0 or 1. Thus terms using more than k differences vanish, even when the repeated variables vary from monomial to monomial. The coefficient of tʳ in ∏ᵢ Lᵢq is the Boolean sum: each assignment has a degree-r weight with leading coefficient 1 in characteristic two.",
    "compute": "Prove the truncated subset identity monomialwise in Lean. Implement each surviving subset S by at most 3^|S| substitutions and extract [tʳ] by gatewise truncation, not interpolation over the two-element field. Target a circuit bound polynomial in verifier size and r times ∑_{j≤k} binom(r,j)3^j. In characteristic other than two, use Lᵢq=q(0)+q(1) and Dᵢq=2q(1/2) for the same cancellation."
  }
}

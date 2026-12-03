{
  "action": "deepen",
  "reason": "The evidence favors joint positivity. Rank 5 is the first rank where a negative b⁴ coefficient remains possible, and only the three- and four-mark groups are unresolved. Certifying those groups would settle the entire quartic layer for arbitrary rank-5 index lists.",
  "hypothesis": {
    "idea": "For rank 5, each quartic group with three or four marks is nonnegative after summing all admissible assignments of its mark multiset, including ties.",
    "why": "At an endpoint n=J+k, the four-mark multiplier is Δ(n). The three-mark multiplier is W=10Δ(n)−Σᵢkᵢ∂ᵢΔ(n)=Σᵢjᵢ∂ᵢΔ(n). Both are translation invariant and polynomial even at collisions. On each weak ordering of columns and distinct mark levels, the summed group is therefore a polynomial of total degree at most 14 in at most eight adjacent gaps.",
    "compute": "Enumerate the weak orderings, merge ties, and write each strict gap as 1+g with g≥0. Sum signed path weights by endpoint before multiplying by Δ or W. Expand each complete group exactly in the product basis ∏ binom(gᵢ,qᵢ); nonnegative coefficients certify every integer gap at once. If a basis coefficient is negative, test actual gap values rather than treating it as a witness. For any negative group value, reconstruct J and extract the full [b⁴] determinant from (8.1); report a counterexample only with its exact negative monomial coefficient."
  }
}

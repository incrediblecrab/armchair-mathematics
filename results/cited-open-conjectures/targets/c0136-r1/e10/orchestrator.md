{
  "action": "deepen",
  "reason": "The displayed exponent-25 witnesses at genus 50 leave weight 24–27 after removing their two largest insertions. Searching by this residual weight tests whether splitting the weight between two large insertions can produce exponent 26, without fixing the number or types of smaller insertions.",
  "hypothesis": {
    "idea": "Test every unexamined genus-50 profile whose two largest exponents have sum at least 119.",
    "why": "The remaining weight is at most 30, so the search is indexed by partitions of integers up to 30 rather than partitions of 147. It includes both profiles near the known witnesses and profiles with two comparable large exponents.",
    "compute": "For r=0,…,30, enumerate partitions λ of r, converting each part j to an insertion τ_(j+1). Append τ_a and τ_b with a+b=149−r and a≥b≥max({2}∪{j+1:j∈λ}). Skip profiles already excluded. Compute T₁₀₀I modulo 5⁶ by exact recursion. Independently verify any nonzero residue and report the full profile and valuation; if all vanish, this rules out excess throughout the stated region."
  }
}

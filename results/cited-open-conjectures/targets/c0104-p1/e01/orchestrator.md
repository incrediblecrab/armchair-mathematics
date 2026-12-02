{
  "action": "team",
  "reason": "Start with three complementary tests: an exact small-minor search, a search that reaches larger indices through boundary coefficients, and a structural test for positivity.",
  "hypothesis": {
    "idea": "A negative coefficient may first appear in a minor with gapped index lists or in a coefficient that survives cancellation near the highest power of x.",
    "why": "Every minor is homogeneous of degree D = sum(I) + sum(J). Setting b = 1 loses no coefficient: [x^u a^v] then certifies the original coefficient of x^u a^v b^(D-u-v).",
    "compute": "1. Enumerate I,J in order of increasing D, including gapped lists, and expand determinants exactly at b=1. 2. For larger shifted and gapped families, truncate in x at the low end and in 1/x after normalization at the high end, retaining exact a-coefficients. 3. Independently test whether a continued-fraction or path representation gives coefficientwise positivity. Recompute any negative hit directly from (8.1), reporting I, J, the monomial, and its integer coefficient."
  }
}

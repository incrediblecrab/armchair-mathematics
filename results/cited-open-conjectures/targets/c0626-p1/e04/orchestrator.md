{
  "action": "deepen",
  "reason": "In C₃⁷, 15 is the smallest possible support size for a triple-free 29-term sequence. The entire minimum-support case is 14 doubled points plus one singleton, with no locality assumption. A quotient turns avoidance for the singleton into linear equations rather than a search over crossing terms.",
  "hypothesis": {
    "idea": "Seek 14 points U in C₃⁷ whose doubled sequence avoids length 15 and whose seven-point subset sums miss a difference. Write Aⱼ for the sums of j distinct indices of U and h for the sum of U. If t∉A₇−A₇, choose the singleton w=−h−t.",
    "why": "A 15-term choice omitting w splits into layers of 7 and 8 distinct indices, so it exists with sum zero exactly when 0∈A₇+A₈. A choice using w leaves two layers of 7; since A₇=h−A₇ by complementation, it has sum zero exactly when t∈A₇−A₇. Thus the two tests are necessary and sufficient.",
    "compute": "Normalize t=e₇ and search projected 14-point configurations in C₃⁶. Write each lift as (uᵢ,xᵢ). For every collision of projected seven-subset sums indexed by I,J, impose ∑ᵢ∈I xᵢ=∑ⱼ∈J xⱼ over F₃. These equations are exact: a nonzero tag difference gives ±t, and reversing I,J gives the other sign. Compute the tag nullspace, quotient out affine tag changes, and test the lifts for 0∉A₇+A₈. For any hit, retain U and w and independently compute the indexed coefficient N₁₅; N₁₅=0 at length 29 with D(C₃⁷)=15 is the certificate."
  }
}

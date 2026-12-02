[
  {
    "idea": "Test width-three covers, starting with λ=(3,2^b,1) and μ=(2^{b+2}) for b=1,…,4, in n=b+3 and b+4 variables. Try (σ,τ)=(1/2,2) and (1,3/2).",
    "why": "For these targets the full semiring test is small. Leading partitions add under multiplication, and their coefficients are positive, so a summand of width greater than three cannot cancel out. Evaluation at 1 excludes products without a difference. Every nonzero difference has width at least two, so the only possible extra factor is a single normalized elementary polynomial.",
    "compute": "In monomial coordinates, form all degree-d normalized σ-Jack cover differences of width at most three, and all products of a normalized e_k with a degree-(d−k) cover difference of width two. These columns suffice by telescoping. Solve rational cone membership for the target; reuse the columns for every other width-three cover of that degree.",
    "progress_signal": "An integer row nonnegative on every listed column and strictly negative on the normalized τ-difference certifies nonmembership in the full semiring, not just the Jack cone."
  },
  {
    "idea": "Look for immediate failure to the right of σ=1 in three variables for (k,2,0) ≽ (k,1,1), k=4,…,7.",
    "why": "At τ=1 the target F(1) is itself a Schur difference. A supporting functional that vanishes there can detect an outward derivative even if a coarse parameter grid misses the failure. Example 4.1 settles k=5 at σ=0, not at σ=1.",
    "compute": "Enumerate all degree-(k+2) products of normalized Schurs and Schur cover differences. Compute F′(1) exactly using Jack parameter α=1/(1+h) modulo h², including the derivative of the normalization. Solve for a rational row L with L≥0 on every product, L(F(1))=0, and L(F′(1))≤−1.",
    "progress_signal": "If feasible, halve h from 1 until exact evaluation gives L(F(1+h))<0, and report that rational τ and L. Infeasibility rules out only first-order escape for that pair."
  },
  {
    "idea": "Test whether a complex-conjugate pair separates normalized Schur differences from the Muirhead semiring at (σ,τ)=(0,1).",
    "why": "No positive-real evaluation can separate this pair of parameters. But at x=(a,b,1+i√u,1−i√u), symmetric polynomials still have real values and evaluation is multiplicative. A Schur cover difference could turn negative before any Muirhead generator needed in its degree does.",
    "compute": "Take a,b in {1/4,1,4} and degrees d=6,…,10. Compute the normalized monomials and their cover differences through degree d, and the degree-d normalized Schur cover differences, as rational polynomials in u. Use univariate root isolation to find intervals in u>0 where all source generators are nonnegative and some target is negative.",
    "progress_signal": "Give a rational u in such an interval, the explicit cover, its exact negative value, and the minimum over the finite source-generator list. A nonnegative minimum certifies all degree-d products by multiplicativity; homogeneity makes higher degrees irrelevant."
  }
]

[
  {
    "idea": "Search just inside the three-row support boundary at k=3. Take λ=(a+3,a+2,a+1,5,4,3,2,1), 4≤a≤7. Set B=(3a+6,12,3) and μ=(B₁−u,B₂+u−v,B₃+v) for (u,v)=(2,3),(3,2),(3,3).",
    "why": "For Y=(y₁,y₂,y₃), B is the largest monomial weight of s_λ[Y+qY+q²Y]: its parts are the sums of successive triples of rows of λ. At B no triangular subtraction is needed. The proposed μ lie inside two dominance bounds at once, where several subtractions contribute.",
    "compute": "The Cauchy kernel from (2.1) gives the desired Schur coefficient as ∏_{c∈μ}[arm(c)+1+3leg(c)] times the P_μ(Y;q,q³)-coefficient of s_λ[Y+qY+q²Y]. Compute monomial weights by skew-Schur branching on the three alphabets yᵢ(1,q,q²), then invert the monomial expansion of P only on [μ,B]. This interval has at most (u+1)(v+1)≤16 partitions, making a full polynomial scan practical.",
    "progress_signal": "Use μ=B as a control: its coefficient before the cell product must equal the top monomial coefficient without subtraction. For an interior hit, report (a,u,v,d) and the negative integer after multiplying by the cell product."
  },
  {
    "idea": "Test the first degrees affected by t for tall three-column sources μ=(3ʳ,2²,1²), r=2,3,4, and every dominated nonhook λ≠μ. Search 2≤k≤12 and k≤d<2k.",
    "why": "In this band exactly two t-layers can contribute. A target whose t=0 Schur coefficient starts late gives the signed linear correction a chance to outweigh it. Unlike an all-k numerator scan, one small Gram calculation tests every proposed k and λ for a source.",
    "compute": "Work modulo (q²⁴,t²). In the Schur Gram matrix obtained from (2.1), the power-sum weight relative to t=0 is exactly 1+m₁(ρ)t modulo t². Orthogonalize on the dominance ideal below μ; it contains only shapes of width at most three, and the Gram matrix at q=t=0 is the identity. Apply (1.1) and write the normalized λ-coefficient as A(q)+tB(q) modulo t². Test A_d+B_{d−k} exactly.",
    "progress_signal": "Record the smallest actual sum with B_{d−k}<0, keeping both summands. A negative sum certifies (μ,λ,k,d); a negative correction canceled by A_d does not."
  },
  {
    "idea": "Move one cell across many rows rather than increasing a fixed displacement. For 6≤r≤10, pad μ by μᵣ=0, set μᵢ−μᵢ₊₁=2+(i mod 2), and take λ=μ−e₁+eᵣ. Test k=2,3,5 through degree 32.",
    "why": "Every proper prefix of λ is exactly one box below μ. In Vandermonde extraction this forces every contributing permutation to be a product of disjoint adjacent swaps: crossing any prefix by more than one unit exceeds μ. The number of competing signed terms therefore grows with the number of rows, but each term stays cheap.",
    "compute": "Enumerate matchings M of the path on r rows. With β=λ+Σ_{i∈M}(eᵢ−eᵢ₊₁), sum (−1)^|M|[x^β]P_μ by Macdonald horizontal-strip branching. At level j the intermediate shape must be the first j rows of μ or those rows minus one cell, since its size is the jth prefix sum of β. Multiply by H_μ and compute modulo q³³ throughout.",
    "progress_signal": "The degree-one coefficient must be +1: the linear term of (2.1) counts the unique common one-box predecessor of μ and λ. At any later negative degree, the even- and odd-matching totals after normalization give a reproducible signed certificate."
  }
]

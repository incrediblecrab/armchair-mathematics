[
  {
    "idea": "At (g,p)=(23,5), an excess at ten marks may survive when the marks are evaluated in blocks of sizes 4, 3, 3.",
    "why": "Ten is the first unresolved length. All shorter lengths satisfy the conjectured bound, and 2g+n−1=55 has exactly one factor of 5. First KdV therefore bounds every ten-mark denominator exponent by 12, just one above the predicted 11. Unlike a five-mark cyclic projection, none of the three block symmetry groups has order divisible by 5.",
    "compute": "Let F be the labelled ten-point polynomial, with no division by 10!. Take α³+α+1=0, irreducible modulo 5. Evaluate first KdV exactly at four copies of 1, three of α and three of z=α²+jα+k, for 0≤j,k<5. Each evaluation needs only 5·4·4=80 subset multiplicity states; every nonempty subset sum is a 5-adic unit. Reduce 5¹²F modulo 5. On a hit, scan the length-ten partitions of 66 by labelled DVV to isolate a tuple.",
    "progress_signal": "A nonzero evaluation guarantees a coefficient of valuation −12. String and dilaton exclude exponents 0 and 1 because shorter lengths are already bounded. Report the individual tuple and its nonzero 5¹²I residue as the certificate; zero evaluations exclude only these specializations."
  },
  {
    "idea": "At (50,5), test Iₐ=⟨τ₂²⁴ τₐ τ₁₂₅₋ₐ⟩₅₀ for 3≤a≤62, starting with (a,125−a)=(62,63).",
    "why": "Here q=25 is the first multiple of 5², and the 26-mark KdV prefactor is 2g+n−1=125. Moreover, every binomial coefficient binom(24,j) distributing the repeated marks across a split is a 5-adic unit, since 24=(44)₅. This tests a triple KdV divisibility factor without having the labelling multiplicities automatically kill split contributions.",
    "compute": "On the background with only t₂=t nonzero and t₀=x, compute the Witten–Kontsevich two-point function through t²⁴ using the string equation u=x+t(u²/2+ℏ²uₓₓ/12) and the Gelfand–Dikii recursion. Extract 24! times the genus-50 coefficient of t²⁴ in ∂ₜₐ∂ₜ₁₂₅₋ₐF at x=0. The same background series serves every a.",
    "progress_signal": "For the first pair, C=24⁵⁰·50!·(5!!)²⁴·125!!·127!! has ν₅(C)=70. Thus the exact integer CI₆₂ being nonzero modulo 5⁴⁵ is precisely an excess certificate. For the other pairs use their own C and threshold ν₅(C)−25; vanishing throughout rules out this family only."
  },
  {
    "idea": "Test for a deficit at (24,13) by determining whether the entire residue 13⁴I vanishes, not just its values at short lengths.",
    "why": "Holmes gives the exact ceiling 4. In a DVV equation pivoted at 2≤d≤5, the pivot denominator is a 13-adic unit. The nonseparating genus-23 term has ceiling 3, and the only positive-genus splits whose ceilings add to 4 are 6+18 and 12+12. Thus there are only two types of lower-genus contribution to check.",
    "compute": "First test ⟨τ₆⁴τ₅₀⟩₂₄, then the remaining tuples with every exponent ≥6: these are partitions of 69 into parts ≥5. If all their scaled residues vanish, stream the other partitions of 69, pivot at the smallest exponent, and compute the complete scaled separating sum modulo 13 from cached genus-6, 12 and 18 residues, retaining labelled multiplicities. Genus-zero splits vanish by degree. All genus-24 merge terms have fewer marks.",
    "progress_signal": "If every core residue and separating sum vanishes, induction on length certifies ν₁₃(D₂₄)≤3, a deficit counterexample. If a separating sum is nonzero, evaluate that tuple and its shorter merge targets to exhibit an individual unit residue. One such unit proves equality at (24,13) by Holmes’s ceiling."
  }
]

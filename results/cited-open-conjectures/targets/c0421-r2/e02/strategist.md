[
  {
    "idea": "Search for primes that divide Legendre values at several fixed nonresidues, allowing a different vanishing row for each.",
    "why": "For p ≡ 3 mod 4, every −s² with p ∤ s must be hit in a counterexample. These conditions can coincide: Q₇(−1) = −92 and Q₃(−4) = −23/2 both vanish modulo 23. This illustrates the filter, not a counterexample; it uses actual zeros rather than prefix root-product signs.",
    "compute": "For each prime 5000 < p ≤ 50000 with p ≡ 3 mod 4, run the recurrence through n = (p−1)/2 at −1, −4, and −9. Reject p immediately if any column survives. For primes passing all three, test the remaining nonresidues, retaining one vanishing index per hit.",
    "progress_signal": "Compare the hit fraction on the held-out columns −s², 4 ≤ s ≤ 20, against nearby primes that failed the filter. An excess there would justify extending the search. Only a verified vanishing index for every nonresidue certifies failure."
  },
  {
    "idea": "Look for primes with 840 dividing p+1 where individual rows cover whole multiplicative-order classes in the norm-one torus.",
    "why": "For z of order d > 2 dividing p+1, put x = (1+z)/(1−z). The inverse pairs {z,z⁻¹} parametrize the nonresidues c = x² exactly once. With Dᵣ(Z) = Σₖ binom(r,k)² Zᵏ, one has Pᵣ(x) = Dᵣ(z)/(1−z)ʳ. Thus Φ_d dividing Dᵣ modulo p gives φ(d)/2 distinct hits in one row. When 840 divides p+1, even the largest block has φ(d) ≤ 8(p+1)/35, small enough to fit in an interior row.",
    "compute": "Take the first four primes p > 5000 congruent to −1 modulo 840. Enumerate inverse pairs using a generator of the norm-one group in F_(p²), label each c by d, and tabulate recurrence zeros by row and order. Count distinct hits, not repeated hits in an already covered block.",
    "progress_signal": "A single row covering a whole block with φ(d) ≥ 16 is more informative than saturation of order-three or order-four blocks. The exact finish is Φ_d dividing ∏ᵣ₌₀ⁿ Dᵣ modulo p for every d > 2 dividing p+1; Frobenius inversion alone guarantees only pairing, not block coverage."
  },
  {
    "idea": "Test whether several families of higher-genus curves contribute complementary zeros at interior indices when Frobenius acts in a single cycle.",
    "why": "Set F(T) = 1−2T+T²/c and n = (p−1)/2. For r ≤ n, [Tʳ]F(T)ⁿ = c^(−⌊r/2⌋)Qᵣ(c) modulo p. For y² = F(Xᵈ), Hasse–Witt row i has its only possible nonzero entry in column pi mod d, with value [T^⌊pi/d⌋]F(T)ⁿ. If p is primitive modulo d, the columns form one cycle: one zero makes the matrix nilpotent. Whether different d hit different nonresidues is the testable hypothesis.",
    "compute": "Take the first six primes p > 5000 primitive modulo each of 11, 19, and 31. For each d, mark the nonresidues hit at r = ⌊pi/d⌋, 1 ≤ i ≤ (d−1)/2; reciprocity of F(T)ⁿ pairs the omitted indices with these. Compare the union with the same number of rows shifted by +1, then scan all remaining rows on the unhit columns.",
    "progress_signal": "Look for each d to add distinct hits missed by the other two, and for the union to beat the shifted-row control. If no column survives the full scan, independently verify ∏ᵣ₌₀ⁿ Qᵣ(Y) ≡ 0 modulo (p, Yⁿ+1). Without such a certificate, the reported evidence still favors the conjecture."
  }
]

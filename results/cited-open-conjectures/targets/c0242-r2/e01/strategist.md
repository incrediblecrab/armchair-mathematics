[
  {
    "idea": "A counterexample at even n could be supported on two reflected copies of a short pattern: S = (k+B) ∪ (n−k−B), where {0,w} ⊆ B ⊆ {0,…,w} and k+w < n/2.",
    "why": "Reflection cancels the odd centered moments exactly. Only two equations remain, and ratios of nearby binomial coefficients turn both into low-degree polynomials. This searches for local binomial identities without guessing which coefficients cancel.",
    "compute": "Test even n from 8194 to 10000 and widths 1 through 7. Skip n if any of n−2,…,n+1 is prime, by the paper’s prime bound. For each mask B set R_i = C(n,k+i)/C(n,k). Clear the common denominator (k+1)⋯(k+w) in Σ_{i∈B}(−1)^i R_i and Σ_{i∈B}(−1)^i R_i(n−2k−2i)^2. Take their polynomial gcd in k and test its integer roots with 0 ≤ k < n/2−w. A gcd modulo 65537 can reject coprime cases first.",
    "progress_signal": "An admissible common root gives the explicit profile F = 1_S. Report n,k,B and the four exact integer moments m_0,…,m_3. No admissible root excludes every mask in the stated range."
  },
  {
    "idea": "A dense profile could have period 3, 5, or 7 except at one to three individual weights.",
    "why": "A few flips can cancel the residual moments of a periodic word without preserving its periodicity. Four moments determine two unknown flip locations, so all three-flip corrections can be tested by guessing just one location.",
    "compute": "Take the first 32 n > 8192 for which none of n−2,…,n+1 is prime. Enumerate all nonconstant masks of the three periods. For each baseline H start with R_j = −m_j(H), j=0,…,3. A flip at k contributes w_k k^j, where w_k = (−1)^k C(n,k)(1−2H(k)). Guess zero or one flip and subtract its contribution. For two remaining flips solve R_{j+2} = sR_{j+1}−tR_j for j=0,1; their locations must be the roots of X²−sX+t. Sieve modulo 65537: distinct locations a,b give determinant R_0R_2−R_1² = w_a w_b(a−b)² ≠ 0 modulo that prime. Handle zero or one remaining flip directly, and verify survivors over the integers.",
    "progress_signal": "Record n, the residue mask, and the distinct flip locations only if the reconstructed Boolean profile has all four integer moments zero. Modular roots alone are not evidence of a counterexample."
  },
  {
    "idea": "Look for a profile with exactly five jumps at n = 4t², one grid point beyond a known deficit-three size. Do not impose reflection symmetry.",
    "why": "Deleting either endpoint of a deficit-four profile leaves a restriction of deficit at least three if nonconstant. Five jumps are also the minimum possible: the first difference has the same deficit on the grid of size N = n−1, and four moment equations on at most four distinct jump locations have no nonzero solution by Vandermonde invertibility.",
    "compute": "Use t = 46,…,60, skipping prime-excluded n. Search jump positions |b−N/2| ≤ 2√N. For five ordered positions, the unique null relation on the columns (1,b,b²,b³) has alternating signs. The Boolean jumps already alternate, so the factors (−1)^b must all have the same sign: search each parity separately. Put V(b) = C(N,b)(1,b,b²,b³). Hash all pair sums and match triple sums for V(b₁)+V(b₃) = V(b₀)+V(b₂)+V(b₄), retaining only b₀<b₁<b₂<b₃<b₄. Hash modulo 65537 and recheck matches with exact integers.",
    "progress_signal": "A verified match gives F(k) = #{i : b_i < k} mod 2. Report the five positions and m_0(F),…,m_4(F): the first four must vanish and the fifth must be nonzero, certifying deficit exactly four."
  }
]

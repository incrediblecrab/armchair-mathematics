[
  {
    "idea": "Look for a zero at q=1 that disappears when the grading is restored. Start with k=3, μ=(11,6,4), λ=(5,4,3,3,2,2,1,1).",
    "why": "If the normalized Schur coefficient F satisfies F(1)=0 but F(2)≠0, its integer coefficients sum to zero without all vanishing. A negative coefficient is then guaranteed. This distinguishes cancellation from the identically zero targets in the log.",
    "compute": "Scan λ of sizes 20–22 with 7–9 parts. Group consecutive triples into Γ and take μ=(Γ₁−i,Γ₂+i−j,Γ₃+j) for 1≤i,j≤3, retaining partitions dominating λ. At q=1, (2.1) gives Jack parameter 1/3. By the dual projection in the log, F(1) vanishes exactly when the monic Jack coefficient of μ in s_λ[X+X+X] vanishes. Compute it in three variables by triangular elimination on [μ,Γ], at most 16 shapes. For zeros, repeat at q=2 with alphabet X+2X+4X and parameters (2,8).",
    "progress_signal": "A zero/nonzero mismatch warrants reconstructing that single F and reporting its first negative degree. Two zero evaluations alone do not establish that F vanishes identically."
  },
  {
    "idea": "Test a four-row plateau where three Weyl subtractions coincide: λ=(2h,h,h,h,h,2), μ=(2h+1,h+1,h,h,h−1,1), h=3,4,5 and k=2,3.",
    "why": "Each adjacent swap inside the four equal rows subtracts the same monomial coefficient, indexed by (2h,h+1,h,h,h−1,2). Thus one subtraction being covered by the identity term is not enough: it occurs three times, and the remaining permutations must compensate.",
    "compute": "Use the six-variable first Macdonald difference operator with eigenvalue Σᵢ q^(μᵢ+k(6−i)). Solve downward in monomials, fixing the top coefficient to ∏[arm+k(leg+1)] from (1.1). Only [λ,μ] is needed: the prefix-sum differences are (1,2,2,2,1), giving at most 108 states regardless of h. Multiply by the Vandermonde and extract x^(λ+(5,4,3,2,1,0)) to obtain the full Schur scalar.",
    "progress_signal": "Record degrees where the tripled subtraction exceeds the identity contribution, then give the signed total over all permutations there. Only a negative total counts; an exact rescue identifies which other weights supply the deficit."
  },
  {
    "idea": "Test mirror-paired central weights at k=2: μ=(m+1,m,m−1), λ=(m,a,b,m−b,m−a), with 6≤m≤10 and ceil(m/2)≤b≤a<m. Start at (μ,λ)=((9,8,7),(8,6,5,3,2)).",
    "why": "Padded to six parts, λ is its own complement in the width-m rectangle. Consequently f(X)=s_λ[X+qX] in three variables satisfies f(X)=(x₁x₂x₃)^(2m)f(X⁻¹). Opposite shifts from (m,m,m) have identical coefficients grade by grade, so negative constant-term contributions at opposite shifts reinforce rather than cancel.",
    "compute": "Set Q=(x₁x₂x₃)^(m−1)P_(2,1)(X;q,q²), obtaining P_(2,1) by orthogonalizing m_(2,1) against e₃ using (2.1). With Δ=∏_{i≠j}(1−xᵢ/xⱼ)(1−qxᵢ/xⱼ), the dual projection gives F=∏[arm+1+2leg]·CT(f Q(X⁻¹)Δ)/CT(Q Q(X⁻¹)Δ). Only weights with each exponent between m−5 and m+5 enter the numerator; compute those by tableau branching on three two-letter alphabets.",
    "progress_signal": "Scan the exact quotient after restoring the cell product, not the signed constant-term numerator. For any negative, report (μ,λ,k,d,[qᵈ]F) and independently recompute that scalar from (1.1) and (2.1)."
  }
]

[
  {
    "idea": "Test for an excess at (g,p)=(55,11) in ⟨τ_a^11 τ_b⟩₅₅, where 5≤a≤15 and b=174−11a.",
    "why": "This is the first genus where Holmes permits exponent 12 instead of the conjectured 11. At n=12 the first-KdV multiplier is 2g+n−1=121. The distinguished twelfth mark makes this a different test from the equal-exponent, eleven-mark case.",
    "compute": "Compute the univariate polynomial A=A₅₅,₁₂(1,…,1,t) by exact first KdV, grouping splits by the number of unit arguments on each side and retaining their binomial multiplicities. Store (Σx)²A in the recursion to clear unstable poles, then divide by (11+t)² before extracting coefficients. For each b, reduce [tᵇ](11¹²A) modulo 11.",
    "progress_signal": "A nonzero residue certifies that the specified integral has valuation exactly −12. Indeed, cycling the eleven unit arguments puts every nonconstant exponent assignment in an orbit of size 11; Holmes makes each scaled summand 11-integral, so only the assignment (a,…,a,b) survives. Zero residues rule out excess for the entire listed family."
  },
  {
    "idea": "Test Iᵣ=⟨τ₂ τ₄⁵ τ₆ τ₇ʳ τ₁₆³⟩ at g=23+2r, p=5, for r=0,1,2. These tuples eliminate every separating DVV term.",
    "why": "Pivot on τ₂. A nonzero separating factor would require a subset of the remaining marks with Σ(a−1)=3h−2≡1 mod 3. Their parts are 3, 5, 6 and 15, with just one 5, so no such subset exists. Every grouped merge coefficient mₐ(2a+1)(2a+3) is divisible by 5, including the τ₄ merge because its multiplicity is five.",
    "compute": "Set q=11+r and let R be the marks remaining after the pivot. Compute H=⟨τ₀² R⟩_{g−1} by two string reductions and exact labelled DVV. Compute the at most four distinct merged integrals Jₐ, then recover the complete Iᵣ from 15Iᵣ=H/2+Σₐ mₐ(2a+1)(2a+3)Jₐ.",
    "progress_signal": "If ν₅(H)≤−q, an excess is forced: either a merged Jₐ already has valuation below −q, or every merge contribution has valuation at least 1−q and cannot cancel H/2. Report the reduced Jₐ or Iᵣ that crosses the bound, not H alone."
  },
  {
    "idea": "Test for a deficit at (g,p)=(20,11), the first genus requiring four factors of 11.",
    "why": "Holmes gives the upper bound 4 exactly, but the one-point denominator has only one factor of 11. The genus-15 exponent-3 witness suggests a cheap first test, ⟨τ₅³τ₁₆³⟩₂₀; if it misses, this genus is small enough to decide the deficit question exhaustively.",
    "compute": "Test that tuple first. If necessary, enumerate all 614154 partitions of 57, setting aᵢ=1+partᵢ and retaining parts of size 1. For each I use normalized labelled DVV with C=24²⁰·20!·∏(2aᵢ+1)!!, N=CI and c=ν₁₁(C). Skip c<4; otherwise test N modulo 11^(c−3). A single working modulus 11¹² suffices: 2aᵢ+1<121 and each factor of 11 in a double factorial costs at least four units of aᵢ−1, so c≤15.",
    "progress_signal": "The first nonzero residue gives a tuple of valuation −4 and settles equality at this pair. If every residue vanishes, the exhaustive divisibility certificate proves ν₁₁(D₂₀)≤3, a deficit counterexample rather than a failure to find a maximizer."
  }
]

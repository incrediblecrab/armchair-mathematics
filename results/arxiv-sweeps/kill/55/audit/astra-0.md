{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Conjecture 6.1. If λ and µ are wide partitions where λi = µi + 1 for some i ∈ [ℓ(λ) − 1] and λj = µj when j ≠ i, then LT (λ) ≥ LT (µ).",
  "reason": "Both shapes have six weakly decreasing positive parts, and only row 5 changes, from 2 to 3. Proposition 2.4 says “If λ is a partition such that µ ⪰ µ′ for all lower subpartitions µ of λ, then λ is wide”; for the six row suffixes, longest first, the minimum row-minus-conjugate prefix sums through each suffix’s row count are (0,0,0,0,1,0) for λ and (0,1,0,0,0,0) for µ, so both are wide. Section 4 specifies “LT (λ), the number of Latin tableaux of shape λ and type λ′”, and §2 after Definition 2.5 says “In this case, each row i contains exactly the entries 1 through λi”, so the extraction correctly counts all fillings without symmetry reduction. The bottom four rows of µ have one forced staircase filling; those of λ have four fillings, all with column symbol sets {1,2,3,4}, {1,2,3}, {1,2,3}, {1}. In λ the top two rows must therefore use 4,5,6 in columns 1–3 and 1,2,3 in columns 4–6, with four ordered arrangements per block, giving LT(λ) = 4·4·4 = 64 < 88 = LT(µ). Section 6 reports verification “for partitions of size n ≤ 22” and gives the different example “λ = (6, 5, 5, 3, 3, 1)”; it neither records this witness nor excludes its size-23 λ.",
  "check_next": "To verify 88 by hand, fill µ’s top two rows left to right. After column 1, each row has one unused eligible symbol; the counts of partial fillings with distinct or equal leftovers are (D,E) = (2,0). Columns 2–5 each introduce one new symbol common to both rows, giving the update (D,E) → (2D + 2E,D). Four updates give (88,32), and column 6 accepts exactly the 88 cases with distinct leftovers."
}

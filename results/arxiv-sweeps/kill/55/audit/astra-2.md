{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Conjecture 6.1. If λ and µ are wide partitions where λᵢ = µᵢ + 1 for some i ∈ [ℓ(λ) − 1] and λⱼ = µⱼ when j ≠ i, then LT (λ) ≥ LT (µ).",
  "reason": "Definition 2.2 requires “µ ⪰ µ′ for all µ ⊆ λ”, exactly the extracted row-subset inequalities, and §4 counts “the number of Latin tableaux of shape λ and type λ′”, not symmetry classes. Both shapes have six weakly decreasing positive parts, and only row 5 changes, from 2 to 3. The rows 564231/645312/4321/321/213/1 give a Latin filling of λ, and deleting the final 3 in row 5 gives one of µ, so both are wide by §2 after Definition 2.5: “any Latin partition λ must be wide”. The unrestricted counts give LT(λ) = 64 < 88 = LT(µ), reversing the conjectured inequality. Section 6 says “The following two conjectures have been verified computationally for partitions of size n ≤ 22”; here |µ| = 22 and |λ| = 23. The example following Conjecture 6.1 is “λ = (6, 5, 5, 3, 3, 1)”, a different shape, and the decrease in §5 item (1) concerns “adding a box to the bottom row”, not row 5 of 6.",
  "check_next": "Recount by filling the bottom four rows first. For λ there are four such fillings; each leaves four choices for the ordered top two rows in columns 1–3 and independently four in columns 4–6, giving 64. For µ the bottom staircase is forced. By swapping symbols 5 and 6 and swapping columns 5 and 6, fix the top-left entry to 5 and the top-row 1 in column 5. The possible column-2 pairs (6,5), (4,5), and (6,4) then admit 6, 8, and 8 completions respectively; restoring the four symmetry choices gives 4(6+8+8) = 88."
}

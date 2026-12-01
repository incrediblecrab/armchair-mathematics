{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Conjecture 6.1. If λ and µ are wide partitions where λi = µi + 1 for some i ∈ [ℓ(λ) − 1] and λj = µj when j ≠ i, then LT (λ) ≥ LT (µ).",
  "reason": "Both shapes are six-row partitions, of sizes 23 and 22 respectively, differing only in row 5, where 2 becomes 3. Section 4 identifies LT (λ) as “the number of Latin tableaux of shape λ and type λ′”, and §1 specifies “row i contains exactly the entries 1 through λi and no entry repeats within a column”, matching the extracted count. For λ the bottom four rows have four fillings, each allowing four ordered fillings of the top two rows on columns 1–3 and independently four on columns 4–6, giving 4·4·4 = 64. For µ the bottom four rows form a forced staircase with 88 completions, so 64 < 88. These positive counts also certify Definition 2.2’s “µ ⪰ µ′ for all µ ⊆ λ”: in any retained subset of rows ν, the Σⱼ min(t,νⱼ) entries with value at most t occupy at most t cells per column, hence no more cells than the first t rows contain. No such witness is recorded: §6 says “The following two conjectures have been verified computationally for partitions of size n ≤ 22”, below |λ| = 23, and §5’s example of “adding a box to the bottom row” is a different move.",
  "check_next": "For λ, verify that the four lower fillings are represented by (4321,213,321,1) and its images under swapping the length-3 rows and swapping columns 2 and 3. For µ, after each of columns 1–5 each top row has one unused eligible symbol: count ordered prefixes by whether those two symbols are equal (E) or distinct (D). Start at (0,2) after column 1 and apply (E,D) → (D,2E+2D) as 4,3,2,1 successively become eligible; the forced last column accepts exactly the D = 88 prefixes."
}

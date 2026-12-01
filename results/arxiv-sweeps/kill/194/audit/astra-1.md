{
  "faithful": false,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§1, Introduction (unnumbered conjecture): “In [15, Section 4.1], Moroz conjectured that, for every sequence P (denoted by P in [15]) determining a pair of positive and alternating Perron expansions, the associated map F_P is nowhere monotone, has jump discontinuities at points of a countable exceptional set IS^{P⁻}, and is continuous elsewhere.” §3.2, immediately before Theorem 3.5: “Recall that the exceptional set IS^{P⁻} in Moroz’s conjecture [15, Section 4.1] is the countable set of numbers in (0, 1] without an alternating Perron representation (see [15, Section 2]).”",
  "reason": "The extraction explicitly exempts 1 from the jump clause, unlike the Introduction’s literal wording; this is harmless at 2/3, and Remark 3.7 states that “for every P, the map F_P is left-continuous on (0, 1]”. The constant rule gives the positive and alternating Lüroth expansions, and every digit used is greater than 1. Writing A_j and H_j for the constant-rule branches, the tail 2^∞ has positive value 1 and alternating value 2/3, the respective fixed points of A_2 and H_2, so 2/3 is an interior, nonexceptional point. Its positive word gives A_2(A_4(1)) = 2/3 and hence F(2/3) = H_2(H_4(2/3)) = 31/36. For k ≥ 2 the proposed sequence gives X_k = 2/3 + 1/[12(k−1)] → 2/3 but F(X_k) = 3/4 + (3k−2)/[36k(k−1)] → 3/4 ≠ 31/36, directly contradicting “is continuous elsewhere” (§1). No such witness is recorded in the supplied text; Remark 3.7 distinguishes the proved case: “The nowhere monotonicity and the analysis of the jumps are established here only for the pair of modified Engel and Pierce expansions.”",
  "check_next": "Inspect Moroz [15, §§2, 4.1] directly to confirm the constant-one branch and endpoint conventions and check whether that source already records or excludes the Lüroth example; its text was not supplied."
}

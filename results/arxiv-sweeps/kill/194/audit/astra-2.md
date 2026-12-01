{
  "faithful": false,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§1, Introduction (unnumbered): “In [15, Section 4.1], Moroz conjectured that, for every sequence P (denoted by P in [15]) determining a pair of positive and alternating Perron expansions, the associated map F_P is nowhere monotone, has jump discontinuities at points of a countable exceptional set IS^{P⁻}, and is continuous elsewhere.” §3.2, immediately before Theorem 3.5: “Recall that the exceptional set IS^{P⁻} in Moroz’s conjecture [15, Section 4.1] is the countable set of numbers in (0, 1] without an alternating Perron representation (see [15, Section 2]).”",
  "reason": "The extraction exempts 1 from the jump claim, unlike the Introduction’s literal wording; this is harmless at 2/3, and Remark 3.7 states that “for every P, the map F_P is left-continuous on (0, 1]”. For the constant-one Lüroth rule, every displayed digit exceeds 1, and the word 2^∞ has positive value 1 and alternating value 2/3, the respective fixed points of A₂(t)=(1+t)/2 and H₂(t)=1−t/2. Thus 2/3 is an interior point outside the exceptional set, and its positive word gives A₂(A₄(1))=2/3 but F(2/3)=H₂(H₄(2/3))=31/36. The adjacent words give X_k=2/3+1/[12(k−1)]↓2/3 while F(X_k)=3/4+(3k−2)/[36k(k−1)]→3/4, directly contradicting the Introduction’s “is continuous elsewhere.” The supplied paper does not record this witness; Remark 3.7 says, “The nowhere monotonicity and the analysis of the jumps are established here only for the pair of modified Engel and Pierce expansions.”",
  "check_next": "Check Moroz [15, §§2, 4.1] directly for the constant-one branch conventions, the original exceptional-set wording, and any prior mention of this Lüroth example; the cited source itself was not supplied."
}

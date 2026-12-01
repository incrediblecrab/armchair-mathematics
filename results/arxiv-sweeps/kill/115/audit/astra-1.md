{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§9, Conclusions and further research (unnumbered): “General formulas would decide the conjectures of [8, Section 7] and [6, Section 3]. They state that the rank classifies the codes H^{t₁,…,tₛ} of a given length for a fixed s, and that the rank and the dimension of the kernel classify all the codes of a given length.”",
  "reason": "The extraction matches the first §9 claim, and allowing translations does not change the classification: Corollary 7.9 says “H and H′ are equivalent if and only if they are permutation equivalent.” For the same prime p=2 and s=3, both triples satisfy Theorem 2.2’s “nonnegative integers with t₁ ≥ 1”, and (1) gives 3·2+2·6=3·4+2·1+4=18, hence common length 2¹⁷=131072. Substitution in (10) gives ranks 7+39+0+1=47 and 31+11+4+1=47; each code contains zero and has 2¹⁸ words, so neither is linear. Theorem 2.5 gives “ker(H) = m + 1 if p = 2”, hence kernel dimensions 2+6+0+1=9 and 4+1+4+1=10; Lemma 4.3 gives “K(D) = µ(K(C))” under equivalence, so the codes are inequivalent. This refutes classification by rank alone, not by rank and kernel dimension together. The supplied paper does not report this pair or exclude it: §9’s “only known for p = 2 and s ∈ {2, 3} [28, 18]” qualifies the rank formulas, not the conjecture.",
  "check_next": "Before claiming novelty, check [8, §7] for the original prime range and [18] for an explicit report of this rank-47 pair."
}

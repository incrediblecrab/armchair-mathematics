{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "Remark 1. In 1986, Forcade, Lamoreaux, and Pollington [7] conjectured that: For each positive integer k, there exists an abelian group (G, ∗) of order k and a surjective map f : {1, 2, . . . , k} → G such that if ij ≤ k, then f (ij) = f (i) ∗ f (j). This is not the same as the conjecture attributed above to Forcade and Pollington in 1990 [6] (cf. [4, 7]).",
  "reason": "The positive integer 195 = 3·5·13 is squarefree, so its only abelian group up to isomorphism is the additive group modulo 195, and surjectivity requires all 195 labels to be distinct. In additive notation f(1) = 0, and every other label is forced by its prime factors, including the endpoint f(195) = f(3) + f(5) + f(13) modulo 195. If every prime-label assignment produces a collision, that refutes exactly the existence claim in Remark 1, not the Introduction’s conditional claim that “the group G given as the codomain in (1) is necessarily abelian”. Reference [6] already singles out the witness in its title: “What is special about 195? Groups, nth power maps and a problem of Graham.” That establishes prior mention of 195; the title alone does not certify nonexistence.",
  "check_next": "Read [6] for its exact conclusion at 195 and inspect a proof or reproducible exhaustion showing that every prime-label assignment has a collision. In particular, any normalization fixing one prime’s label to 1 modulo 195 must justify why nongenerator labels can be discarded."
}

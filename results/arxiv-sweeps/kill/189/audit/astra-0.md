{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "Remark 1. In 1986, Forcade, Lamoreaux, and Pollington [7] conjectured that: For each positive integer k, there exists an abelian group (G, ∗) of order k and a surjective map f : {1, 2, . . . , k} → G such that if ij ≤ k, then f (ij) = f (i) ∗ f (j).",
  "reason": "The positive integer 195 is in scope, and a surjection between two sets of size 195 must be bijective. Since 195 = 3·5·13 is squarefree, every abelian group of that order is cyclic; in additive notation, f(1) = 0 and, for example, f(195) = f(3) + f(5) + f(13) modulo 195. Ruling out all prime labelings that give 195 distinct sums therefore refutes the existence claim in Remark 1, not the later abelianness claim: “This is not the same as the conjecture attributed above to Forcade and Pollington in 1990 [6] (cf. [4, 7]).” The 195 obstruction is already known from Forcade and Pollington [6], “What is special about 195? Groups, nth power maps and a problem of Graham.”",
  "check_next": "Consult [6] for the original nonexistence result. To validate the new computation independently, check that its exhaustion covers all prime labels modulo 195 and does not assume without proof that f(2) generates the group."
}

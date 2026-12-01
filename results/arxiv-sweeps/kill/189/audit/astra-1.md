{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "Remark 1. In 1986, Forcade, Lamoreaux, and Pollington [7] conjectured that: For each positive integer k, there exists an abelian group (G, ∗) of order k and a surjective map f : {1, 2, . . . , k} → G such that if ij ≤ k, then f (ij) = f (i) ∗ f (j). This is not the same as the conjecture attributed above to Forcade and Pollington in 1990 [6] (cf. [4, 7]).",
  "reason": "The extraction matches Remark 1, and 195 is a positive integer. Since 195 = 3·5·13 is squarefree, every abelian group of that order is cyclic, and a surjection from 195 inputs onto 195 residues is a bijection. In additive notation the product rule forces f(1) = 0 and, at the inclusive boundary, f(195) = f(15) + f(13) = f(3) + f(5) + f(13) modulo 195; unique factorization gives the prime-sum rule for every input and ensures its converse. A correct exhaustion therefore refutes the existence conjecture in Remark 1, not the separate 1990 conjecture. The witness value is already explicitly singled out in reference [6], “What is special about 195? Groups, nth power maps and a problem of Graham.”",
  "check_next": "Consult [6] for its precise nonexistence result; the title establishes prior mention, not a proof. To credit the reported search independently, verify that it covers every assignment of residues to primes up to 195 and that any pruning preserves all possible bijections."
}

{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "Question 14.8 (Least periods at primes of type II). Section 13 gives the set of n with m | a_A(n) and its density. Is the least period of a(n) mod p^e at a prime of type II always p^e, or 2p^e when the sign of Lemma 13.2(a) is −? This holds in every case we computed.",
  "reason": "Section 1.2 specifies “A ⊆ N is a set of allowed cycle lengths”, and Definition 13.1 says “p is of type I for A if [1 ∈ A] = [p ∈ A], and of type II otherwise”; since 1 ∈ {1, 3} and 2 ∉ {1, 3}, the prime 2 is type II. Lemma 13.2(a) specifies “For every e ≥ 1 and n ≥ 0” and “For p = 2 the sign is + except for e = 2”, so the proposed least period at e = 1 is 2. Yet the proof of Lemma 13.2(c) (§A.11.11) already records the entire case: “By (a) with e = 1, a(n) ≡ a(n mod 2) (mod 2) with a(0) = 1 and a(1) = [1 ∈ A].” Both initial residues are 1, so every term is 1 modulo 2: 2 is a period, but 1 is the least positive period. The first four counts are 1, 1, 1, 3, with the identity and the two 3-cycles counted at n = 3.",
  "check_next": "Independently verify parity for every n by pairing each allowed permutation with its inverse: every nonidentity one contains a 3-cycle and differs from its inverse, leaving exactly the identity unpaired."
}

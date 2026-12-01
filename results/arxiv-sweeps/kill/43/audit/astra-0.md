{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "Question 14.8 (Least periods at primes of type II). Section 13 gives the set of n with m | a_A(n) and its density. Is the least period of a(n) mod p^e at a prime of type II always p^e, or 2p^e when the sign of Lemma 13.2(a) is −? This holds in every case we computed.",
  "reason": "Definition 13.1 says “p is of type I for A if [1 ∈ A] = [p ∈ A], and of type II otherwise”; since A = {1,3} contains 1 but not 2, the prime 2 is type II. Lemma 13.2(a) specifies “For every e ≥ 1 and n ≥ 0” and “For p = 2 the sign is + except for e = 2”, so the proposed least period at e = 1 is 2. Yet Lemma 13.2(c) says of the zero set, “For p = 2 it is empty if 1 ∈ A”, and its proof in Appendix A.11.11 gives “a(n) ≡ a(n mod 2) (mod 2) with a(0) = 1 and a(1) = [1 ∈ A]”. Thus every residue is 1: the least positive period is 1, not 2, and the paper already records this entire case in parity form without naming it as a counterexample. By hand, a(3) = 1 + 2 = 3 and a(4) = 1 + 4·2 = 9, counting the identity and the two cyclic orders on each triple.",
  "check_next": "Verify the parity independently by pairing each admissible permutation with its inverse. Every nonidentity one contains a 3-cycle and differs from its inverse, leaving exactly the identity unpaired for every n, including n = 0."
}

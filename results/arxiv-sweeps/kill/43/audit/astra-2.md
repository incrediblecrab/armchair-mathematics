{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "Question 14.8 (Least periods at primes of type II). Section 13 gives the set of n with m | a_A(n) and its density. Is the least period of a(n) mod p^e at a prime of type II always p^e, or 2p^e when the sign of Lemma 13.2(a) is −? This holds in every case we computed.",
  "reason": "Definition 13.1 says “of type I for A if [1 ∈ A] = [p ∈ A], and of type II otherwise”, so the prime 2 is type II for A = {1,3}: 1 is allowed and 2 is not. Lemma 13.2(a) specifies “For every e ≥ 1 and n ≥ 0” and “For p = 2 the sign is + except for e = 2”, so at e = 1 the proposed least period is 2. The counts for n = 0, 1, 2, 3 are 1, 1, 1, 3; for every n, inversion pairs each allowed permutation containing a 3-cycle with its distinct inverse, leaving only the identity unpaired. Thus every count is odd: 2 is a period, but 1 is the least positive period. Lemma 13.2(c) already says of the zero set Z(p), “For p = 2 it is empty if 1 ∈ A”; modulo 2 this records the constant residue 1 for the entire class, without singling out {1,3} as a counterexample.",
  "check_next": "No further search is needed. Substitute [1 ∈ A] = 1 in Appendix A.11.11, proof of Lemma 13.2(c): “By (a) with e = 1, a(n) ≡ a(n mod 2) (mod 2) with a(0) = 1 and a(1) = [1 ∈ A].”"
}

{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction (unnumbered): “In 1849, de Polignac [17] conjectured that every odd number greater than 3 can be represented as the sum of an odd prime and a power of 2.”",
  "reason": "The extraction preserves the domain and summands: §1 states, “Let P be the set of all odd primes and N be the set of all positive integers,” and even allowing k = 0 would not help because an odd prime plus 1 is even. The witness 127 is odd and greater than 3; for k = 1 through 6, the differences 127 − 2^k factor respectively as 5×25, 3×41, 7×17, 3×37, 5×19 and 3×21. For k ≥ 7 the difference is at most 127 − 128 = −1, so no exponent yields an odd prime. The disproof is already known: §1, citing Erdős [12, Theorem 3], says “there exists an arithmetic progression of positive odd integers such that none of them are of the form p + 2ᵏ”; this establishes prior counterexamples without identifying 127 itself.",
  "check_next": "The arithmetic is exhaustive. To attribute 127 itself to Erdős, check [12] for an explicit mention or verify that 127 belongs to the progression constructed there."
}

{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction (unnumbered): “In 1849, de Polignac [17] conjectured that every odd number greater than 3 can be represented as the sum of an odd prime and a power of 2.”",
  "reason": "§1 states: “Let P be the set of all odd primes and N be the set of all positive integers.” Requiring k ≥ 1 loses no representation: the difference of two odd integers is even, whereas 2^0 = 1 is odd. The witness 127 is odd and greater than 3; subtracting 2^1 through 2^6 gives 5×25, 3×41, 7×17, 3×37, 5×19 and 3×21, respectively, and every higher power is at least 128. The disproof is already known: §1 reports that Erdős [12, Theorem 3] “showed that there exists an arithmetic progression of positive odd integers such that none of them are of the form p + 2ᵏ”. That result refutes the universal claim without identifying 127 as a member of the progression.",
  "check_next": "The arithmetic is conclusive. To attribute the specific example 127, verify that a cited source names it or gives a progression containing it."
}

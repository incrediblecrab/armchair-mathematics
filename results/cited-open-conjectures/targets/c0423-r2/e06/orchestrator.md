{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. On the less-tested branch t≡1 mod 3, two primes may jointly force a representation even when neither prime does so alone. This can be tested exactly without a size cutoff.",
  "hypothesis": {
    "idea": "There are distinct primes p,q between 11 and 47 such that omission is impossible whenever both (−t/p) and (−t/q) equal +1.",
    "why": "Under omission, every integral rotation of a three-square vector must keep all three coordinates nonzero mod 5. When both symbols are +1, there are two integral rotation choices at each prime. The four compositions obtained by taking a p-step and then a q-step must also preserve that condition; the single-prime scans did not impose these joint constraints.",
    "compute": "For each prime pair, enumerate the four bad sign axes mod 5 and all projective directions mod p and mod q with the required norm symbols. Discard states where any integral one-step rotation creates a zero mod 5. For each surviving p-step, rotate the original q-direction by the same matrix mod q, determine its two integral q-steps, and test both endpoints mod 5. Zero surviving states certifies a new exclusion; report stage counts and rotation matrices for the first such pair. As a control, t=22 with vector (3,3,2) must survive every pair for which both symbols are +1. A surviving modular state is not a counterexample."
  }
}

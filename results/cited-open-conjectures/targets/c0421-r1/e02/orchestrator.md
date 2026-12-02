{
  "action": "deepen",
  "reason": "The missing progression \(p\equiv7\pmod8\) admits a three-candidate filter: a counterexample must hit all three, and primes that do can be tested for full coverage.",
  "hypothesis": {
    "idea": "Test whether at least one of \u22121, \u22123+2s, and \u22123\u22122s survives, where s²=2 mod p. If this stronger claim fails, prioritize those primes for the full test.",
    "why": "Since 2 is a square and \u22121 is a nonresidue, the last two candidates are nonresidues: they equal \u2212(s\u22121)² and \u2212(s+1)². Changing the choice of s only exchanges them.",
    "compute": "Sweep primes p ≡ 7 mod 8 through 100000 in increasing order. Evaluate the three candidates by the exact Q recurrence through m=(p\u22121)/2, stopping each at its first zero. If all three are hit, test the remaining nonresidues. For each prime retain either a survivor c with c^m=\u22121 and B(c) nonzero modulo p, or a vanishing row for every nonresidue. Only the latter certifies a counterexample."
  }
}

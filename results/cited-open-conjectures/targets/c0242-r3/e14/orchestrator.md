{
  "action": "deepen",
  "reason": "No counterexample is known from these searches. At 8282, the first open dimension, the two end blocks must each be constant or alternating, and the central block must be constant. This gives a small seed for an unrestricted search without assuming reflection symmetry.",
  "hypothesis": {
    "idea": "Every allowed boundary seed at n=8282 is either inconsistent with the remaining prime rows or extends only to a constant profile.",
    "why": "Write A_i=F(i) and b=F(8273+i)−A_i, constant for i=0,…,9. Constancy of D_4139²F gives A_{i+5}=A_i+h mod 2 for i=0,…,4 with one fixed h. The quadratic sequence S_i=D_2069⁴F(i) has parity A_i+A_{i+3}+b. Substituting the five-step relation into its zero third differences gives A_{i+2}=A_{i+4} for i=0,…,3. Together these force A_i=A_0+ih mod 2 throughout 0,…,9. Thus F(4139+i) is constant for i=0,…,4. Now S_i mod 4 is constant on 1,…,5; its zero third differences extend that residue to 0,…,6, forcing F constant on [4138,4144].",
    "compute": "Carry every allowed (A_0,h,b,central bit). For primes 8269 then 8263, subtract b from D_pF: the known overlap is zero, and each remaining entry has magnitude at most one. Use the first and last modular rows to extend the end patterns through index 19. At 4133 the end contributions sum to a constant, so the four rows reduce to vanishing 13th differences of central bits; their magnitudes are at most 4096<4133. Use these to extend the constant block to [4133,4149], then run labeled joins starting at 4129 and 4127. Accept a counterexample only with an explicit nonconstant profile and four exact zero moments; an exhausted search at 8282 would be a dimension bound, not a proof of the conjecture."
  }
}

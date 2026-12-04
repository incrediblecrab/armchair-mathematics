{
  "action": "synth",
  "direction": "P",
  "reason": "Make the finite-certificate reduction usable one exponent at a time. An actual characteristic-zero obstruction identifies the exceptional primes to check, without the coarse uniform prime bound. This targets a checkable Lean lemma, not a claim of separation.",
  "hypothesis": {
    "idea": "Fix an exponent a. Clear denominators in a rational unit-ideal certificate for one infeasible template index to obtain a nonzero integer N in its circuit-equation ideal. For each prime p dividing N, it suffices to find one index, possibly different, with a unit-ideal certificate modulo p.",
    "why": "In the quotient by the combined equations, N is zero. Each lifted modular certificate makes its prime divisor p a unit, so N is also a unit. The quotient is therefore trivial, ruling out feasibility over every field at that exponent.",
    "compute": "Prove the ideal-combination lemma independently of the unverified template code. Test it on the one-gate targets x+2 and x+3: the first is feasible exactly in characteristic 2, the second exactly in characteristic 3. Then connect the lemma to the layout equations and audit the compiled dependency chain."
  }
}

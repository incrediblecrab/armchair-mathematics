{
  "action": "deepen",
  "reason": "The evidence favors (2), and no exact counterexample has emerged. The most useful remaining check is whether all predicted null vectors stay independent when restricted to unbounded affine topes. Another matching determinant would not settle that point.",
  "hypothesis": {
    "idea": "For each proper cyclic flat K with J = I∖K and |J| > 1, the unbounded Varchenko block has corank at least β(N/K)μ⁺((N|K)*) after reduction modulo either 1−b_J or 1+b_J.",
    "why": "Only a lower bound is needed. If it holds at both primes for every K, the distinct factors can be multiplied before specializing b_i=q; the degree and leading coefficient then force (2).",
    "compute": "Write the kernel construction over the residue field for b_J=σ, σ=±1. Derive the sign in h_p V=e_p+(−1)^(rk(N/K)−1)σe_{−p}, then exhibit a full-rank minor of the lifted null rows using only unbounded-tope columns. Check annihilation also when a column restricts to a sign pattern that is not a tope. Finally verify that the specialization and degree steps use neither realizability nor (1)."
  }
}

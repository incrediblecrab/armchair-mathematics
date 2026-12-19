{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. At 8205, the least unresolved size, the zero seed leaves 4084 possible first nonzero indices. Excluding them would settle both 8205 and 8206 without assuming reflection symmetry.",
  "hypothesis": {
    "idea": "At n=8205, the only ternary reflection difference satisfying T₀=T₂=0 is a=0.",
    "why": "Rigidity would make a deficit-four interpolant even about 8205/2, lowering its degree bound from 8201 to 8200, contrary to the bound at 8204 upon restriction. At 8206, rigidity on both overlapping windows would force period two, and nonconstant parity profiles have M₀≠0.",
    "compute": "Fix the established zeros at 0–14 and 4099–4102. For each first nonzero t=15,…,4098, normalize a_t=1 by complementation. Join the signed binomial and shifted-row congruences at descending primes 4102<p≤8205−t, extending each prefix through 8205−p; Lucas makes later entries irrelevant at that join. Record the first empty join for each t and check all surviving tails over the integers, including t=4095,…,4098 where no prime is eligible. If a nonzero vector survives, test its Boolean completions; report a counterexample only with explicit support and exact M₀=M₁=M₂=M₃=0."
  }
}

{
  "action": "swarm",
  "reason": "Search equal- and unequal-degree pairs separately. For unequal degrees, if A and B are the higher- and lower-degree cyclotomics and d is their degree gap, then (A+B)−(A+B)*=(1−x^d)B, where * denotes reversal. Thus every reciprocal irreducible factor is cyclotomic. Equal-degree sums have no such restriction and can be searched efficiently in the trace variable.",
  "hypothesis": {
    "idea": "Test three routes: equal-degree pairs with a reducible trace polynomial, unequal-degree pairs with a nonreciprocal factor of constant term ±1, and common-power substitutions that split an otherwise irreducible non-cyclotomic factor.",
    "why": "These detect different failure modes. In particular, a low-degree sum can satisfy the conjecture while a lift fails: if a prime p divides both n and m, then Φ_{pn}(x)+Φ_{pm}(x)=(Φ_n+Φ_m)(x^p).",
    "compute": "Enumerate all pairs n<m with φ(n),φ(m)≤64. For equal degree 2r, factor x^(−r)(Φ_n+Φ_m) in y=x+1/x, then factor the pullbacks in Q[x]; for unequal degrees, factor directly. Separately test common-prime lifts beyond the cutoff. For any hit, give the indices, exact product identity, and a proof that at least two irreducible factors, counted with multiplicity, are non-cyclotomic. Do not count scalar content."
  }
}

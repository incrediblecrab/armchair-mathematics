{
  "action": "deepen",
  "reason": "A resultant bound controls both totients, not just their gap. It can turn the quartic search through 100000 into an all-index result and give a finite search for each proposed octic divisor.",
  "hypothesis": {
    "idea": "Test whether any unequal-totient sum has a nonreciprocal monic unit divisor F from the 502 quartics or from the degree-eight polynomials of height at most 2.",
    "why": "At a root α of F, divisibility forces Φ_n(α)=−Φ_m(α). If neither index is a prime-power multiple of the other, the cyclotomic resultant is 1, so this value is a unit. If the ratio is p^a, the ideal (Φ_n,Φ_m) contains p: modulo the smaller-index polynomial the larger is divisible by p, and its resultant shows the quotient by p is a unit. Thus |Res(F,Φ_n)| is at most p^deg(F), and likewise for m. In contrast, for fixed nonreciprocal irreducible F these resultants grow at least as C·M(F)^φ(n), where M(F)>1 is its Mahler measure.",
    "compute": "For each F certify a positive lower bound C=∏_α∏_{j≥1}(1−r_α^j), with r_α=min(|α|,1/|α|), using root enclosures and a rigorous tail bound. No r_α equals 1, and the cyclotomic product formula gives the stated resultant lower bound. With D=max(φ(n),φ(m)), use p≤max(n,m)≤2D² to solve C·M(F)^D≤(2D²)^deg(F) for a certified cutoff. Enumerate the surviving indices and match opposite residues Φ_k mod F, using modular filters before exact division. For any hit, report the indices, F, and the exact factorization after stripping all cyclotomic factors with multiplicity."
  }
}

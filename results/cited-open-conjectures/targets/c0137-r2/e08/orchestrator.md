{
  "action": "deepen",
  "reason": "The sextic search left reciprocal factors of equal-totient sums unresolved. Their trace polynomials through degree six have degree at most three, making a complete search over all indices more tractable than moving to octics.",
  "hypothesis": {
    "idea": "Test whether a distinct equal-totient pair has a non-cyclotomic reciprocal factor of degree 2, 4, or 6 that is not its entire non-cyclotomic part.",
    "why": "Write such a primitive factor as f=x^d g(x+1/x), with d≤3 and leading coefficient 1 or 2. Reciprocity and the known root exclusion give 1/2<|z|<2, so every trace root has modulus <5/2; Vieta bounds give a finite list of g. If f divides the sum, each R_j=|Res(f,Φ_j)| divides |Res(Φ_n,Φ_m)|. Thus both resultants must be 1 except possibly for an odd-index mirror pair (n,2n).",
    "compute": "Enumerate the trace list exactly, discarding reducible, cyclotomic, and real-rooted f. For each survivor use the Möbius product to bound |log R_j−φ(j)log M(f)|, where M is Mahler measure. Bound off-circle terms geometrically; for unit-circle roots use an explicit linear-forms-in-logarithms bound on |1−z^k|. Since M(f)>1 and φ(j)/2^ω(j)≥√(j/30), this gives a finite initial ceiling for R_j=1. Tighten it with certified continued fractions of arg(z)/(2π) before enumerating indices. For mirror pairs with even R_n, separately test odd n dividing 2^s−1 for some s≤deg f, as required by reduction modulo 2. Group surviving indices by totient and compare exact remainders modulo f for opposite values. For every hit strip all cyclotomic factors and exhibit two positive-degree residual factors before claiming a counterexample."
  }
}

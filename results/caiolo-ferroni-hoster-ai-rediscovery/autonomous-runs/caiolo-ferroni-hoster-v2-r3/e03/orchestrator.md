{
  "action": "deepen",
  "reason": "Shortening selected spike legs changes the base polynomial while preserving the exact Eulerian increment per relaxation. The shortened family still admits a small flat-type recurrence, so the search can cover whole parameter ranges rather than sample individual matroids.",
  "hypothesis": {
    "idea": "Over F₂ take v=Σe_i, retain v and every e_i, and retain e_i+v only for i>s. Test 1≤s≤r−2. Relax the lexicographically first h surviving odd transversals, for 0≤h≤2^(r−s−1).",
    "why": "A non-tip coatom is the kernel of an odd-weight normal a, intersected with the ground set. It contains one point from each intact leg and misses precisely the shortened legs with a_i=1. It has rank r−1 exactly when it misses at most one leg: any r−1 distinct legs project to a basis modulo v. The coatoms missing no leg are the surviving circuit-hyperplanes.",
    "compute": "Start with 7≤r≤30 and all s. Group partial transversals by counts of used intact and shortened legs and parity p of shifted choices. With u intact and w shortened legs unused, the number of non-tip coatom extensions is (1+w)2^(u−1) if u>0, and [p odd]+w[p even] otherwise. Group tip-containing flats by the two leg counts. Check small ranks by direct flat enumeration, then use incidence inversion for G₀ and form G_h=G₀+h·γ(A_r). Test common endpoint sign separators first. Where they fail, isolate discriminant and leading-coefficient zeros in h and use exact Sturm counts at integer representatives of each region and at integer boundaries. Report a counterexample only with explicit (r,s,h), the exact polynomial, and a certified negative-root count below its squarefree degree."
  }
}

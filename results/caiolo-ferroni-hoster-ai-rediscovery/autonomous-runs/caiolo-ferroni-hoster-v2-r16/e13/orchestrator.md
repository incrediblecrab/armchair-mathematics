{
  "action": "deepen",
  "reason": "Test elongations of projective geometries. Unlike a deletion, an elongation makes all low-nullity subsets Boolean flats while preserving dense projective flats above them. The transition moves with one integer parameter, and exact inversion needs only flat sizes and span dimensions.",
  "hypothesis": {
    "idea": "Search the rank-R truncations of N = PG(m−1,q) ∨ U_{k,n}, where ∨ is matroid union on the same n=(q^m−1)/(q−1) points. Prioritize k just below, at, and just above (q^j−1)/(q−1)−j, the nullity of a projective rank-j flat.",
    "why": "At each threshold an entire dimension of projective flats changes from dependent to free. Testing adjacent k at the same truncation rank R isolates that change without changing the polynomial degree. This probes interacting constraints at several ranks, rather than only exceptional hyperplanes.",
    "compute": "Write [b]=(q^b−1)/(q−1). A size-s set of span dimension a has N-rank min(s,a+k); it is an N-flat exactly when s−a<k or s=[a]. For truncation retain flats of rank <R and the whole ground set as top of rank R. Above a fixed (a,s) flat, the number of (b,t) flats of a retained type is the Gaussian binomial {m−a choose b−a}_q times Σ_{i=a}^b {b−a choose i−a}_q (−1)^(b−i) q^binom(b−i,2) binom([i]−s,t−s), by Möbius inversion on projective spans. Use these counts in the logged DH*=U recurrence. Start with q=2,3,4,5,8, m=5,…,10, k=1,…,40 and all feasible 5≤R≤40. Screen by exact square-free Sturm counts on gamma; for any failure report (q,m,k,R), the exact polynomial, and a root-count certificate, independently recomputing it by reduced dual-kernel inversion."
  }
}

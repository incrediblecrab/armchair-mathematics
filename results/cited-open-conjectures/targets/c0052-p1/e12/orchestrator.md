{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. Odd-size quartics are a promising next case: unlike a search for one universal separator, a pairwise test can certify every prefix even when the separator moves with the final block size.",
  "hypothesis": {
    "idea": "For odd N and d=4, the quadratic γ-polynomials contributed by compatible prefix states share a separator for each fixed sufficiently long suffix. The separator may depend on the suffix.",
    "why": "For quadratics with positive leading coefficients, a separator is a point where every quadratic is nonpositive. These sublevel sets are intervals, so pairwise overlap suffices. For two rows F,G, overlap is equivalent to Δ(F+λG)≥0 for every λ≥0; this discriminant is only quadratic in λ.",
    "compute": "Take the shortest suffix (r,β) of size at least 12 and extract the y,z layer of total degree 10, since odd-size quartics carry the factor yz. For each β and parity of r, compute the state quadratics exactly. Test pairwise overlap by eliminating λ and isolating sign changes in r, checking admissible integers only; handle zero rows and degree drops separately. Check N<12 directly. If a pair fails, test reachable prefixes for that suffix: only an actual word and index with negative γ-discriminant count as a counterexample."
  }
}

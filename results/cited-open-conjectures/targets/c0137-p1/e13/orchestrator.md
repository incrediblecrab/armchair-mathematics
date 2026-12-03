{
  "action": "deepen",
  "reason": "Test equal-totient degree-10 factors. Positivity gives a useful filter beyond the octic bound: a candidate cannot have any real root. The remaining reciprocal candidates can be enumerated without factoring high-degree sums.",
  "hypothesis": {
    "idea": "No distinct equal-totient pair has a monic non-cyclotomic irreducible factor of degree 10.",
    "why": "For D≥342, M^D≤K^10 and K^24<2^D force M<2^(5/12). For a reciprocal decic, pairing inverse roots then bounds the absolute values of its first five power sums by 10, 10, 10, 11, 12. Newton identities and reciprocity determine the whole polynomial from these five integers.",
    "compute": "Enumerate that catalogue exactly; discard reducibles, cyclotomics and polynomials with a real root. Use Graeffe bounds to discard M^12≥32 and test whether every survivor has M^5≥2. If so, K^50<2^D excludes all survivors for D≥16384: use the logged k=6,7 bounds from 16384 to 101^3, then 50(2s²+2s+2)<s³ for s≥101. Below 16384, hash Φ_t values at modular roots of each survivor within each totient, looking for opposite residues; check collisions by exact division. For nonreciprocal decics, Smyth makes K^25<2^D sufficient: compute Bézout bounds only for pairs failing the separation test, then factor any unresolved sums exactly. For any hit, strip cyclotomics with multiplicity and exhibit two positive-degree factors of the remainder before claiming a counterexample."
  }
}

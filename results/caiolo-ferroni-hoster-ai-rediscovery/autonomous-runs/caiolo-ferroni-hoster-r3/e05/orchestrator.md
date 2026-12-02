{
  "action": "deepen",
  "reason": "The rank-9 near-collision survived adding a line between the summands. Instead, change the incidences inside the projective summand. A rank-3 projection makes this search inexpensive: the exact quartic depends on the plane configuration only through its point, line, and point–line incidence counts.",
  "hypothesis": {
    "idea": "Take a surjection π:F_q^7→F_q^3 and a spanning point set N⊆PG(2,q). Let C(N) be the restriction of PG(6,q) to the points in ker π and those projecting to N. Test U(2,m+1)⊕C(N). The full plane recovers the near-collision family; thinning N along selected lines changes its flag counts without changing rank.",
    "why": "Every flat of C(N) is uniquely represented by its linear span U, and π(U) is the span of a flat D of N. A projected chain therefore uses at most one point and one line of N. This permits testing many realizable incidence patterns without enumerating rank-9 lattices.",
    "compute": "For a flat of type (a,D), where a=dim(U∩ker π), the number of subflats of type (a',D') for a fixed D'≤D is the Gaussian binomial [a choose a']_q times q^((a−a')rk(D')). Use these counts and the direct-product lattice to compute the gamma quartic exactly. Sweep explicit small-plane restrictions and larger unions of lines or subplanes. For each configuration, isolate the real zeros in m of the discriminant and leading coefficient, then test integer m≥1 in every chamber and at integral boundaries. Count negative roots of the square-free quartic by Sturm; proximity to −1 is not a failure. For any deficit, give q, N, and m and independently certify H* by twisted-kernel inversion."
  }
}

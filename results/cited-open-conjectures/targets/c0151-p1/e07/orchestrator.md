{
  "action": "deepen",
  "reason": "Test a sufficient condition for all K₄-free graphs at once, rather than extending the blow-up search one core at a time. It uses only densities on at most six vertices and is exact at the balanced tripartite graph.",
  "hypothesis": {
    "idea": "Put B=A/n, p=tr(B²), and cₖ=tr(Bᵏ). Every K₄-free graph with p>4/9 satisfies at least one of L=p/2−1/18−2c₃≥0 or F=4/9−p−15c₆+12c₅+4c₄−(32/9)c₃≥0.",
    "why": "Both L and F lower-bound 4/9−s⁺/n². For L, every eigenvalue of B is at least −1/2 by the Rayleigh bound across the positive and negative supports of an eigenvector. Thus s⁻/n²≥2(p³−c₃), and p³≥3p/4−1/4. For F, use f(x)=−15x(x+8/15)(x−2/3)². It is nonpositive for x≥0, and f(−z)≤1 for z≥0, with its maximum at z=1/3. Hence tr(B²f(B))≤s⁻/n²; expansion gives F. The two tests are complementary: F is exact at balanced tripartite graphs, while L handles balanced bipartite graphs where F is negative.",
    "compute": "First test L and F in rational arithmetic on weighted cores, minimizing F subject to L≤0 and p≥4/9. If no obstruction appears, expand F in six-vertex K₄-free induced densities and seek a rational flag-algebra certificate for that constrained minimum being nonnegative, subdividing the density range if needed. If both tests fail on a graph, use its integer blow-up and compute an exact spectral lower witness: failure of the moment tests alone is not a counterexample."
  }
}

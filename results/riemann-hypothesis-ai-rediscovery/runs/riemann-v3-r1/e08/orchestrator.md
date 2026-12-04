{
  "action": "synth",
  "reason": "Neither direction is settled. `notP_of_boundary_gap` turns one strict inequality into a refutation, but its boundary hypothesis ranges over infinitely many points. Combine it with a uniform truncation bound to obtain a finite certificate that every counterexample would admit.",
  "direction": "notP",
  "hypothesis": {
    "idea": "On a closed rational rectangle inside the right strip, approximate ζ by A_N(s) = ∑_{n=1}^N n^(−s) + N^(1−s)/(s−1). Seek a rational interior point p whose modulus is certifiably smaller than the modulus on a finite boundary mesh.",
    "why": "For N ≥ 1, Re(s) ≥ σ₀ > 0 and |s| ≤ M, comparing the Dirichlet tail with its integral gives |ζ(s)−A_N(s)| ≤ e = (M/σ₀)N^(−σ₀), first for Re(s)>1 and then by continuing the convergent remainder. Conversely, an isolated right-strip zero admits a rational rectangle with positive boundary minimum. Choose p near the zero, then N large, then the mesh fine; the strict gap survives all three approximations.",
    "compute": "Formalize the remainder bound first. If |s−1| ≥ d > 0 on the rectangle, use L = N log N + N((log N)/d + 1/d²) to bound |A_N′|. For a boundary mesh G of covering radius δ, check |A_N(p)| + 2e + Lδ < min_{g∈G}|A_N(g)| by outward rational enclosures. Feed that inequality to `notP_of_boundary_gap`; only a Lean-checked passing rectangle settles `answer_notP`."
  }
}

{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Conjecture 7.7 (Petrie independence). As g → ∞ the face condition is asymptotically independent of the Petrie cycle type: for every fixed doubled cycle type θ ∈ D_N, Pr[τ ∈ C_θ | φ ∈ C_N] = Pr[τ ∈ C_θ] (1 + o(1)). Equivalently R_g → 1, i.e. ρ_U ∼ p_g.",
  "reason": "Section 7.2 says “Conjecture 7.8 is the case θ = (N/2)² of Conjecture 7.7”, so “fixed” cannot mean a partition of constant size. The identity pattern 1^N is doubled because N = 8g − 4 is even, and Conjecture 7.7 neither records nor excludes it as an exception to “every fixed doubled cycle type θ ∈ D_N”. For each allowed σ, exactly one of the (N−1)!! perfect matchings gives τ = id, namely α = σ²; then φ = σ⁻¹ has 2g−1 ≥ 3 separate 4-cycles, so F cannot occur. For the witness’s separate face matching, φ visits columns 0, 3, 2, 1 in order and φ⁴(i,0) = (i+2,0); since m = 2g−1 is odd, this orbit has length 4m = N, proving Pr(F) > 0. The identity-type ratio is therefore exactly zero for every g ≥ 2, refuting the universal assertion but not its two-long-cycle special case.",
  "check_next": "To defend a narrower reading, identify a restriction on “fixed” that excludes 1^N while admitting (N/2)². The limit R_g → 1 for the latter type requires a separate argument."
}

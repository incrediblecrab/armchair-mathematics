{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Conjecture 7.7 (Petrie independence). As g → ∞ the face condition is asymptotically independent of the Petrie cycle type: for every fixed doubled cycle type θ ∈ D_N, Pr[τ ∈ C_θ | φ ∈ C_N] = Pr[τ ∈ C_θ] (1 + o(1)). Equivalently R_g → 1, i.e. ρ_U ∼ p_g.",
  "reason": "The identity on [N] is a fixed pattern as N varies: its N copies of 1 satisfy Lemma 2.6’s criterion “every length occurs with even multiplicity.” For every g ≥ 2, σ has m = 2g − 1 disjoint 4-cycles on N = 4m labels, and τ is the identity exactly when α = σ², one matching of 2m transpositions, so its unconditional probability is 1/(N−1)!! > 0. For that matching φ = σ³ has m ≥ 3 cycles, so the identity type cannot occur on F. For the separate matching exhibiting F, φ visits columns 0, 3, 2, 1 in order and φ⁴(i,0) = (i+2,0) modulo m; since m is odd, this gives one 4m-cycle, so Pr(F) > 0 and the claimed ratio is exactly zero. The supplied text neither records this obstruction nor states an identity-type exception. The witness refutes the universal clause, not the single-curve limit: §7.2 calls Conjecture 7.8 “the case θ = (N/2)² of Conjecture 7.7”.",
  "check_next": "Clarify whether “fixed” was intended to require a bounded number of cycles as N grows. That additional hypothesis would exclude 1^N, but it does not appear in the quoted conjecture."
}

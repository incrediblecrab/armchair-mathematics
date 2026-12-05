# Can two receivers share a quantum advantage in the parallel (n, 2) random access code? (arXiv:2611.12753): work in progress

**A mathematical statement from a quantum information paper.** Satyaki Manna, Arindam Mitra and Sumit Mukherjee, *Sequential vs parallel Strategies for Sharing Quantum Advantage in Communication Tasks*, [arXiv:2611.12753v1](https://arxiv.org/abs/2611.12753v1) (quant-ph, November 9, 2026), Sections II-C and V-A (pages 3, 4, 9, 10 and 11).

**Claim.** For every n ≥ 4 and every parallel qubit strategy for the (n, 2) random access code with two receivers,

(S₁ + S₂)/2 ≤ S_C(n, 2) = 1/2 + C(n − 1, ⌊(n − 1)/2⌋) 2⁻ⁿ,

so min(S₁, S₂) ≤ S_C(n, 2): the two receivers cannot both beat the classical value. The bound is attained by sending the majority bit to both receivers.

**Status.** Not finished. Lean proves the reduction of the quantum statement to a vector inequality, and the vector inequality for every even n from 10 to 98, hence the claim for every n from 10 to 99 (see [Lean](#lean) for the exact theorems and what is still missing). The cases n = 4 to 9 and n ≥ 100 rest on the run record and the referee's check (below); they are not re-checked here and not yet in Lean.

**In plain words.** Alice gets n random bits and sends one qubit. A channel turns that qubit into two qubits, one for each of two receivers. Each receiver is asked for one of the n bits, chosen at random, and must guess it. Classically, the best either receiver can do is S_C(n, 2), for example by Alice sending the majority bit. The paper shows that for n = 2 and n = 3 the two receivers cannot both do better than that, and leaves larger n open. The claim is that the same holds for every n ≥ 4: whatever the encoding, the channel and the measurements, the two success probabilities average at most S_C(n, 2).

## The statement

**The open question** (page 11): "Note that, for n > 2, since the combined figure of merit is not necessarily bounded by the classical value C_d, the possibility of sharing quantum advantage remains open."

**The model**, from the rendered pages:

- "Consider an (n, d)-random access code (RAC), in which Alice receives a string x = x₁⋯xₙ drawn uniformly at random from [d]ⁿ. The receiver receives the input y chosen uniformly from [n] and must guess x_y correctly. The average success probability for this task is then S(n, d) = (1/(n dⁿ)) Σ_{x,y} p(b = x_y | x, y)." (Eq. (61), page 10)
- Alice's outcome is trivial in Section V, "so that σ_{1|x} = ρ_x ∈ 𝒮(ℂᵈ) represent the prepared states" (page 9).
- "After the preparation, Alice applies a channel Λ ∈ 𝒞(ℋ_B, ℋ_{B₁} ⊗ ℋ_{B₂} ⊗ ⋯ ⊗ ℋ_{Bₙ}) and sends system Bᵢ to Bobᵢ, who measures M^i_{yᵢ} ∈ 𝓜(ℋ_{Bᵢ}). We place no restriction on Λ, but we require dim ℋ_{Bᵢ} = d for all i" (page 4).
- "We write Sᵢ for the value of Bobᵢ and S_C(n, d) := C_d(W)" (page 10). Note (a) on page 10 gives S_C(n, 2) = 1/2 + C(n − 1, ⌊(n − 1)/2⌋) 2⁻ⁿ (11/16 for n = 4 and n = 5).
- Proposition 2 (page 10) settles n = 2 for every d and (n, d) = (3, 2). For d ≥ 3 the paper does not determine S_C(n, d).

**Our reading.** The sentence says only that sharing "remains open"; it names no direction. We test d = 2, n ≥ 4, two receivers: every parallel strategy has min(S₁, S₂) ≤ S_C(n, 2), and we prove the stronger (S₁ + S₂)/2 ≤ S_C(n, 2). This settles the qubit case, not the paper's question for d ≥ 3.

## The proof

The proof was found by GPT-6.2 Astra in run x011-r1 of the cross-field experiment and checked by hand by an independent referee, Claude Fable 5.2, who supplied four steps the run asserted without proof and replayed the exact computations.

**1. Reduction to vectors.** Write ρ_x = ½(𝟙 + m_x·σ), let Tᵢ be the Pauli transfer matrix of the marginal channel to Bobᵢ, and let o_{iy} be the Bloch vector of M^i_y(1) − M^i_y(2), so |m_x|, |o_{iy}| ≤ 1. Because x is uniform, every bias term averages out of Eq. (61), and

(S₁ + S₂)/2 ≤ 1/2 + E‖Σ_y s_y v_y‖/(2n), with v_y = (T₁ᵀo_{1y} + T₂ᵀo_{2y})/2 and s_y = ±1 the sign of x_y.

**2. The channel constraint.** For orthonormal a, b ∈ ℝ³ and unit c, d, the operators σ_aᵀ ⊗ σ_c ⊗ 𝟙 and σ_bᵀ ⊗ 𝟙 ⊗ σ_d anticommute, so any unit combination of them is a Hermitian involution, whose expectation in the normalized Choi state is at most 1. This gives ‖T₁a‖² + ‖T₂b‖² ≤ 1. So the top two eigenvalues of Q = (T₁ᵀT₁ + T₂ᵀT₂)/2 sum to at most 1, and since (z·v_y)² ≤ zᵀQz, all v_y lie in one ellipsoid with squared semiaxes (q, 1 − q, 1 − q), 1/2 ≤ q ≤ 1.

**3. The vector inequality.** It remains to show F = E‖Σ_j s_j v_j‖ ≤ β_n = E|Σ_j s_j| for such vectors, because 1/2 + β_n/(2n) = S_C(n, 2). Write v_j = (√q a_j, √(1 − q) t_j) with a_j² + |t_j|² ≤ 1, and ℓ = Σ_j |a_j|.

- *Odd n.* Each of the n + 1 one-coordinate deletions of a signed sum keeps the ellipsoid, and they add up to n times the full sum, so F_{n+1} ≤ (n + 1)β_n/n = β_{n+1} for even n.
- *Jensen.* F² ≤ qW + (1 − q)(n − W) with W = Σ a_j². This settles ℓ ≤ β² (using n ≤ 2β²) and q ≤ β²/n.
- *Smoothing.* Otherwise put u = (1 − q)/q and f_τ(z) = |z| + (τ − |z|)₊²/(2τ). Pointwise √(A² + u|Y|²) ≤ f_τ(A) + u|Y|²/(2τ). The average of the convex function f_τ(Σ_j s_j a_j) is largest at the vertex (1, …, 1, ℓ − ⌊ℓ⌋, 0, …, 0), E|Y|² ≤ n − ℓ²/n, and with τ = c(n − ℓ²/n), c ≥ (β + √n)/(2β²), it suffices that the vertex value Φ(ℓ, τ) is at most β.
- *Even 10 ≤ n ≤ 98.* On each cell [max(k, β²), k + 1] the tangent of the concave τ(ℓ) bounds it above, and the vertex value is jointly convex and nondecreasing in τ, so the two endpoint inequalities suffice: 1,840 exact rational inequalities in all (rational c instead of the run's c in ℚ(√n)).
- *Even n ≥ 100.* An analytic bound: rounding ℓ up to an odd integer, a midpoint estimate of the smoothing excess, and monotonicity of n·C(n, n/2)²4⁻ⁿ.
- *n = 4, 6, 8.* A weighted Cauchy–Schwarz certificate with exact vertex evaluations (n = 4, 6), the smoothing cells (n = 8 up to ℓ = 7), and a separate estimate on the tie shell ℓ > n − 1.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). It is **partial**: the formal statement is complete and faithful, and the layers below are proved, but `SharingBound` itself is not yet proved for n = 4 to 9 or n ≥ 100.

**The formal statement** (`QuantumRACSharing/Statement.lean`). Qubit states are positive semidefinite 2×2 complex matrices of trace 1; a channel from one qubit to two is its Choi matrix J = Σ |a⟩⟨a′| ⊗ Λ(|a⟩⟨a′|), positive semidefinite with Tr_{B₁B₂} J = 𝟙 (Choi's theorem); Λ(ρ) = Σ ρ_{aa′} Λ(|a⟩⟨a′|); each receiver gets the partial trace and, for each query y, a two-outcome POVM; Sᵢ is Eq. (61). `SharingBound` says (S₁ + S₂)/2 ≤ S_C(n, 2) for every n ≥ 4 and every such strategy, and `NoSharedAdvantage` that the two cannot both exceed it. S_C(n, 2) is the closed form of Note (a); that it is the classical optimum is the paper's and is not formalized. `QuantumRACSharing/Sharp.lean` checks the conventions: the majority-and-copy strategy at n = 4 is admissible and both receivers score exactly 11/16 (computational-basis data only), and the channel ρ ↦ ρ ⊗ |0⟩⟨0| is admissible and gives Bob₁ exactly ρ, not its transpose, for every ρ (`traceOutB2_append`).

**Proved** (every theorem listed in `QuantumRACSharing/Audit.lean` depends only on `propext`, `Classical.choice` and `Quot.sound`):

| Layer | File | Main theorems |
|---|---|---|
| Reduction (steps 1 and 2) | `Bloch.lean`, `Reduction.lean`, `Assembly.lean` | `reduction`, `channelConstraint`, `meanNorm_le_beta`, `classicalValue_eq`, `ellipsoidBound_odd`, `sharingBound_of_ellipsoidBound : (∀ n ≥ 4, Even n → EllipsoidBound n) → SharingBound` |
| Smoothing framework | `Smoothing.lean`, `Vertex.lean`, `Cert.lean` | `sqrt_le_smooth`, `smooth_convex`, `signMean_le_vertexExp` (the vertex bound), `ellipsoidBound_of_smoothCert` |
| Certificates, even 10 ≤ n ≤ 98 | `CertQ.lean`, `CertSound.lean`, `CertTable.lean` | `smoothCert_of_certOK`, `ellipsoidBound_mid` |
| The bound for 10 ≤ n ≤ 99 | `Final.lean` | `sharingBound_10_99`, `noSharedAdvantage_10_99` |

**Audit.** The package has not been built as Lake modules yet (it is not yet wired into the repository's `lean/` entry point or CI). Its module files, concatenated in import order with each file in its own section, compiled as one file on GitHub Actions (the repository's Lean sandbox, Lean v4.36.0 with Mathlib v4.36.0, network off; run 47451161226 on December 4, 2026, 6 min 19 s including the 45 kernel certificate checks). Verbatim output of that file, whose last part is the list of `QuantumRACSharing/Audit.lean`:

```
QuantumRAC.noSharedAdvantage_of_sharingBound depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.sharp_four depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.pauli_anticomm depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.hermitian_decomp depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.psd_bloch depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.channelConstraint depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.reduction depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.meanNorm_le_beta depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.classicalValue_eq depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.beta_succ_of_even depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.ellipsoidBound_odd depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.sharingBound_of_ellipsoidBound depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.sqrt_le_smooth depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.smooth_convex depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.smooth_mono depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.linear_le_beta_sqrt depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.signMean_le_vertexExp depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.signExp_eq_sum depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.ellipsoidBound_of_smoothCert depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.smoothCert_of_certOK depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.ellipsoidBound_mid depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.sharingBound_10_99 depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.noSharedAdvantage_10_99 depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.appendChoi_isChannel depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.traceOutB2_append depends on: [propext, Classical.choice, Quot.sound]
QuantumRAC.traceOutB1_append depends on: [propext, Classical.choice, Quot.sound]
```

**Not yet proved in Lean:** `EllipsoidBound n` for n = 4, 6, 8 (the Cauchy–Schwarz certificates and the tie-shell estimate) and for even n ≥ 100 (the analytic bound). With them, `sharingBound_of_ellipsoidBound` gives `SharingBound`.

## Credit

The proof was found by GPT-6.2 Astra (OpenAI) in run x011-r1 of the cross-field experiment. It was checked by hand by Claude Fable 5.2 (Anthropic), acting as an independent referee, who supplied four steps the run asserted without proof (b_n ≥ 1/2, the sign of the off-tie transverse coefficient for h ≤ 1, monotonicity when rounding ℓ up, and the vertex list of the clipped order simplex) and replayed the exact computations on a remote Wolfram kernel. The Lean was written with Claude Opus 5.5, with lemmas drafted with GPT-6.2 Astra; every Lean file was compiled on GitHub Actions.

## Prior work

None found for n ≥ 4. The nearest is [arXiv:2608.08329](https://arxiv.org/abs/2608.08329), on the 2 → 1 code.

# A proof of the N′-mode bound in Gaussian thermometry (arXiv:2610.02625)

**A mathematical statement from a physics paper.** Jiaxin Liu, Zuoxian Wang and Danyue Ma, *Gaussian Fisher Information Is Superadditive*, [arXiv:2610.02625v1](https://arxiv.org/abs/2610.02625v1) (quant-ph, October 2, 2026), Supplemental Material, Sec. S6.

**Result.** For every number N′ of modes, all widths νᵢ ≥ 1, all real responses μᵢ, and every passive network followed by one homodyne per output (every Lagrangian subspace of recorded quadratures), the Fisher information obeys

F = ½ Tr[(C⁻¹∂C)²] ≤ (4 − 2√2) Σᵢ μᵢ²/Γ(νᵢ),  Γ(ν) = min{2ν², (ν + 1)²}.

The paper proves this for two modes and for three ports, a vacuum ancilla included, and leaves N′ ≥ 4 open. Lean proves it for every N′ from the paper's own definitions (see [Lean](#lean)).

**In plain words.** Measuring a temperature (or any parameter that only changes the widths of independent Gaussian modes) by passing the modes through beam splitters and phase shifters and then measuring one quadrature of each output can beat measuring each mode separately. The paper shows that for two modes the gain is at most a factor 4 − 2√2 ≈ 1.1716, a 17.16% gain, and asks whether more modes can do better. They cannot: the same factor bounds every number of modes and every such network.

## The statement

Read from the rendered pages of arXiv:2610.02625v1.

- Page 15, Eq. (S19): "Take two uncorrelated modes with covariances ν₁I₂ and ν₂I₂, each width at least the vacuum value 1, and one parameter Θ that enters the state only through those widths. Write μᵢ = Θ∂_Θνᵢ for the response of each width". Then "Θ²F_i^loc = μᵢ²/Γ(νᵢ), Γ(ν) = min{2ν², (ν + 1)²}", and the benchmark F_local^max is the sum of the F_i^loc over the modes (page 11).
- Page 16, Proposition 1: "For any widths ν₁, ν₂ ≥ 1 and any responses μ₁, μ₂, F_Bell/F_local^max ≤ Ξ(ν₁, ν₂) ≡ [Γ(ν₁) + Γ(ν₂)]/(ν₁ + ν₂)² ≤ 4 − 2√2 = 1.171573. (S20)" The second inequality "is reached only at (ν₁, ν₂) = (1, ν_c), up to mode exchange", with ν_c = 1 + √2.
- Page 17: "Take N modes with widths νᵢ and responses μᵢ, a passive N-port network U followed by one homodyne per output, and record the real quadrature of each output. The records have covariance C_kl = Σᵢ νᵢ Re(U_ki U*_li), their response is the same sum with μᵢ in place of νᵢ, and the Fisher information is ½Tr[(C⁻¹∂C)²]".
- Page 19, Eq. (S28): "Let N′ count the modes together with any vacuum ancillas, let L ⊂ ℝ^{2N′} be the Lagrangian subspace of the N′ commuting quadratures that the homodynes record, and let A hold an orthonormal basis of L in its rows, so that the records are y = Ax with covariance C = AVAᵀ and response ∂C = ADAᵀ, D = ⊕ᵢ μᵢI₂." The Fisher information is ½Tr[(C⁻¹∂C)²], and the Lagrangian condition is uᵀΩv = 0 on L.
- Page 20, Eq. (S33): "The universal bound for N′ modes is a statement about Q. With G = diag(gᵢ), gᵢ = νᵢ²/Γ(νᵢ), the inequality F ≤ (4 − 2√2) F_local^max for every response vector λ is Q ⪯ 2(4 − 2√2) G."

Here V = ⊕ᵢ νᵢI₂, Ω = ⊕ᵢ J with J the 2 × 2 symplectic block, and λᵢ = μᵢ/νᵢ. A vacuum ancilla is a mode with ν = 1 and μ = 0. F_local^max = Σᵢ μᵢ²/Γ(νᵢ), so (S33) for every λ is the same as F ≤ (4 − 2√2) Σᵢ μᵢ²/Γ(νᵢ) for every μ.

## What the paper proves and leaves open

- **Two modes.** Proposition 1 bounds the Bell homodyne at 4 − 2√2, and Proposition 2, with the paper's reduction of every passive two-mode network to the beam-splitter family, extends the bound to every passive two-mode network followed by two homodynes (pages 16 and 17).
- **Three ports.** Proposition 3 computes the supremum over every passive three-mode network, and its Corollary covers two modes and one vacuum ancilla. "For three modes with ancillas among them the same reading gives the bound of Proposition 1 at N′ = 3" (pages 18 and 19).
- **N′ ≥ 4, open.** Page 20: "Proposition 3 settles N′ = 3, ancillas included. For N′ ≥ 4, Proposition 1 rests on one algebraic lemma, Eq. (S33) under Σᵢ Qᵢ = I and Eqs. (S31)–(S32)." The paper supports it numerically (sequential quadratic programming at N′ = 3, 4 and 5, and network optimizations in 1,337 configurations, page 18) but does not prove it.

The paper does not call this a conjecture. What is proved here is the physical bound for every Lagrangian subspace, not the relaxed algebraic lemma, which keeps only Σᵢ Qᵢ = I and Eqs. (S31)–(S32) in place of isotropy.

## The proof

Write k = 4 − 2√2 and N = diag(ν), M = diag(μ).

**1. The scalar inequality.** Γ(a) + Γ(b) ≤ k(a + b)² for a, b ≥ 1. This is the second inequality of Eq. (S20), which the paper proves; Lean proves it again, by the ratio b/a, with s = √2 and only Γ ≤ 2ν² and Γ ≤ (ν + 1)²:

- If (s − 1)a ≤ b ≤ (s + 1)a, then k(a + b)² − 2a² − 2b² = (2s − 2)(b − (s − 1)a)((s + 1)a − b) ≥ 0.
- If b ≥ (s + 1)a, then with u = (s + 1)a − 1 − s ≥ 0 and t = b − (s + 1)a ≥ 0, k(a + b)² − 2a² − (b + 1)² = u² + 2su + t[(3 − 2s)(b + (s + 1)a) + 2ka − 2] ≥ 0. Equality holds at (a, b) = (1, 1 + √2), the paper's extremal pair.
- If a ≥ (s + 1)b, exchange a and b.

Put f(ν) = Γ(ν)/k − ν² and d(ν) = max{0, f(ν)}. Step 1 says f(a) + f(b) ≤ 2ab. Since f(1) = 2/k − 1 = √2/2 > 0, taking a = 1 gives f(b) ≤ 2b ≤ 2ab, so d(a) + d(b) ≤ 2ab for all a, b ≥ 1, whatever the signs of f(a) and f(b). Also Γ(ν) ≤ k(ν² + d(ν)).

**2. The unitary.** Split A = [A_q | A_p] into its position and momentum columns. Orthonormal rows give A_qA_qᵀ + A_pA_pᵀ = I and isotropy gives A_qA_pᵀ = A_pA_qᵀ, so U = A_q + iA_p is unitary, and C = A_q N A_qᵀ + A_p N A_pᵀ = Re(U N U†), ∂C = Re(U M U†). This is the paper's own N-mode form on page 17.

**3. The identity.** For a real symmetric Z, put H = U†ZU, S = U†Z Ū and hᵢ = Hᵢᵢ (real). Expanding C = ½(UNU† + ŪNUᵀ) gives

2 Tr(CZCZ) = Σᵢⱼ νᵢνⱼ (|Hᵢⱼ|² + |Sᵢⱼ|²).

S is symmetric, and SS† = H². Only isotropy is needed for the second fact: SS† − H² = U†Z(ŪUᵀ − UU†)ZU and ŪUᵀ − UU† = 2i(A_qA_pᵀ − A_pA_qᵀ) = 0.

**4. The bound.** Keep the diagonal of the H term, Σᵢⱼ νᵢνⱼ|Hᵢⱼ|² ≥ Σᵢ νᵢ²hᵢ². In the S term use νᵢνⱼ ≥ ½(dᵢ + dⱼ) and the symmetry of S: Σᵢⱼ νᵢνⱼ|Sᵢⱼ|² ≥ Σᵢ dᵢ Σⱼ|Sᵢⱼ|² = Σᵢ dᵢ (H²)ᵢᵢ ≥ Σᵢ dᵢhᵢ². So 2 Tr(CZCZ) ≥ Σᵢ (νᵢ² + dᵢ)hᵢ² ≥ (1/k) Σᵢ Γ(νᵢ)hᵢ², that is

Σᵢ Γ(νᵢ) hᵢ² ≤ 2k Tr(CZCZ) for every real symmetric Z.

**5. The conclusion.** Tr(∂C Z) = Re Tr(MH) = Σᵢ μᵢhᵢ. By Cauchy–Schwarz, (Tr ∂C Z)² ≤ (Σᵢ μᵢ²/Γ(νᵢ))(Σᵢ Γ(νᵢ)hᵢ²) ≤ 2k (Σᵢ μᵢ²/Γ(νᵢ)) Tr(CZCZ). C is invertible, since xᵀCx ≥ |Aᵀx|² = |x|². Take Z = C⁻¹∂C C⁻¹, which is symmetric; then Tr(∂C Z) = Tr(CZCZ) = Tr[(C⁻¹∂C)²] = 2F, so (2F)² ≤ 2k S · 2F with S = Σᵢ μᵢ²/Γ(νᵢ) ≥ 0, hence 2F ≤ 2kS and F ≤ k Σᵢ μᵢ²/Γ(νᵢ). This is (S33).

The constant cannot be lowered, already at two modes: at (ν₁, ν₂) = (1, 1 + √2) the second inequality of (S20) is an equality, so the Bell homodyne with responses μᵢ = Γ(νᵢ) reaches F = (4 − 2√2) Σᵢ μᵢ²/Γ(νᵢ). The paper notes that no physical family of responses with a mode at exactly ν = 1 attains it, since there μ₁ = 0; such families only approach it.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). **It is full** for the mathematical statement: it states the bound from the paper's definitions and proves it for every N′. What it takes from the paper without formalising is the physics (see [What is not claimed](#what-is-not-claimed)).

**The formal statement** (`GaussianThermometry/Statement.lean`). Coordinates of ℝ^{2N′} are indexed by `Fin 2 × Fin n`, with (0, i) the position and (1, i) the momentum of mode i, a fixed relabelling of the paper's (q₁, p₁, q₂, p₂, …) applied to V, D, Ω and A alike.

```lean
noncomputable def Γ (ν : ℝ) : ℝ := min (2 * ν ^ 2) ((ν + 1) ^ 2)
def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
def Ω (n : ℕ) : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ := blockDiagonal fun _ => J
def blockScalar {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ :=
  blockDiagonal fun i => x i • (1 : Matrix (Fin 2) (Fin 2) ℝ)
noncomputable def fisher {n : ℕ} (A : Matrix (Fin n) (Fin 2 × Fin n) ℝ) (ν μ : Fin n → ℝ) : ℝ :=
  (1 / 2) * trace (((A * blockScalar ν * Aᵀ)⁻¹ * (A * blockScalar μ * Aᵀ)) ^ 2)
def MultimodeBound : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ ν μ : Fin n → ℝ, (∀ i, 1 ≤ ν i) →
    ∀ A : Matrix (Fin n) (Fin 2 × Fin n) ℝ, A * Aᵀ = 1 → A * Ω n * Aᵀ = 0 →
      fisher A ν μ ≤ (4 - 2 * Real.sqrt 2) * ∑ i, μ i ^ 2 / Γ (ν i)
```

A * Aᵀ = 1 says the n rows of A are orthonormal, and A * Ω n * Aᵀ = 0 says their span is isotropic; an isotropic subspace of dimension n in ℝ^{2n} is Lagrangian, so the hypotheses say exactly that the rows of A are an orthonormal basis of a Lagrangian subspace L. Every Lagrangian L has such a basis, so quantifying over A is quantifying over L. Mathlib's matrix inverse is 0 for a singular matrix, so the bound alone could hold for a junk reason; `cov_isUnit` proves that C = AVAᵀ is invertible under the hypotheses, and `homodyne_lagrangian` exhibits an A that meets them for every n (one homodyne on the position of each mode), so the statement is not vacuous.

**The proof.**

- `GaussianThermometry/Scalar.lean`: `Γ_add_le` (step 1), `dd_add_le` and `Γ_le_k_mul`.
- `GaussianThermometry/Core.lean` works with real matrices only. With P = A_q, Q = A_p, X = PᵀZP, Y = QᵀZQ and W = PᵀZQ, one has H = X + Y + i(W − Wᵀ) and S = X − Y − i(W + Wᵀ). `trace_quadratic` proves Tr(CZCZ) = Σᵢⱼ νᵢνⱼ(Xᵢⱼ² + Yᵢⱼ² + Wᵢⱼ² + Wⱼᵢ²) (step 3). `trace_response` proves Tr(∂C Z) = Σᵢ μᵢ(Xᵢᵢ + Yᵢᵢ). Isotropy PQᵀ = QPᵀ gives XY = WW, which is the statement that S and H have equal row norms. `sum_bound` is step 4 as an inequality between finite sums, and `core` is (Tr ∂C Z)² ≤ 2k(Σᵢ μᵢ²/Γ(νᵢ)) Tr(CZCZ).
- `GaussianThermometry/Main.lean`: `cov_eq` and `iso_of` translate AVAᵀ and AΩAᵀ into P and Q, `cov_isUnit` proves C invertible, `fisher_le` proves the bound for every n, and `multimodeBound : MultimodeBound` follows.

`GaussianThermometry/Audit.lean` fails the build on `sorryAx` or on any axiom other than the standard three. No proof uses `native_decide`. Its output on GitHub Actions (December 4, 2026), compiling the five modules concatenated as one file in the repository's Lean sandbox (Lean and Mathlib v4.36.0):

```
GaussianThermometry.Γ_add_le depends on: [propext, Classical.choice, Quot.sound]
GaussianThermometry.dd_add_le depends on: [propext, Classical.choice, Quot.sound]
GaussianThermometry.sum_bound depends on: [propext, Classical.choice, Quot.sound]
GaussianThermometry.trace_response depends on: [propext, Classical.choice, Quot.sound]
GaussianThermometry.trace_quadratic depends on: [propext, Classical.choice, Quot.sound]
GaussianThermometry.core depends on: [propext, Classical.choice, Quot.sound]
GaussianThermometry.cov_isUnit depends on: [propext, Classical.choice, Quot.sound]
GaussianThermometry.fisher_le depends on: [propext, Classical.choice, Quot.sound]
GaussianThermometry.homodyne_lagrangian depends on: [propext, Classical.choice, Quot.sound]
GaussianThermometry.multimodeBound depends on: [propext, Classical.choice, Quot.sound]
[exit 0]

```

The package's own `lake build` in `lean.yml` has not run yet; it runs when this branch is pushed.

**Planted defects.** Two altered copies of the same file were compiled in the same sandbox, and both failed, as they should. Both altered statements are false, by the paper's two-mode example at (ν₁, ν₂) = (1, 1 + √2). A failing proof shows only that the proof depends on the change, not that the altered statement is false; the falsity comes from the example.

- **A smaller constant.** Every 4 − 2√2 replaced by 4 − 2√2 − 1/1000. All three cases of the scalar inequality `Γ_add_le` fail (`linarith failed to find a contradiction`; a `field_simp` step in `Γ_le_k_mul` also fails, incidentally), and the audit then reports `sorryAx` for `Γ_add_le`, `dd_add_le`, `core`, `fisher_le` and `multimodeBound` (exit 1). The altered statement is false: at (ν₁, ν₂) = (1, 1 + √2) the Bell homodyne with μᵢ = Γ(νᵢ) reaches the ratio 4 − 2√2 exactly (Eqs. (S19) and (S20)), and two vacuum ancillas read separately make N′ = 4 without changing either side.
- **A different Γ.** Γ(ν) = min{2ν², (ν + 1)² + 1}, with the lemma Γ ≤ (ν + 1)² + 1 adjusted to match, so only the mathematics changes. The two cases of `Γ_add_le` that use the heterodyne entry fail, and the audit reports `sorryAx` for the same five theorems (exit 1). The altered statement is false: just above ν = 1 + √2 the new Γ still equals 2ν², and then Γ(1) + Γ(ν) = 2 + 2ν² exceeds (4 − 2√2)(1 + ν)², which the same Bell example turns into a violation.


## Numerical tests

The independent referee also tested the bound numerically on a remote Wolfram kernel (December 4, 2026), with 2,800 random instances and a perturbation scan. These tests are supporting evidence, not part of the proof, and their scripts and outputs are not in this folder.

## What is not claimed

- **The physics is the paper's.** That a passive network followed by one homodyne per output records exactly a Lagrangian subspace of quadratures, and that ½Tr[(C⁻¹∂C)²] is the Fisher information of those records, is taken from the paper's Sec. S6 as the definition of the problem and is not formalised. Lean proves the matrix inequality that the paper reduces the question to.
- **Not the relaxed lemma.** The paper says the N′ ≥ 4 case "rests on one algebraic lemma", Eq. (S33) under Σᵢ Qᵢ = I and Eqs. (S31)–(S32) only. That relaxed lemma is not proved here; the proof uses isotropy directly.
- **Gaussian measurements beyond homodyne.** Only the class the paper bounds is covered: passive networks followed by homodynes, ancillas in vacuum. Squeezed ancillas, heterodyne and general Gaussian measurements are outside the statement.
- **Not refereed.** The proof was checked by one independent referee and by Lean, not by peer review.

## Prior work checked (December 4, 2026)

None found that proves or refutes the N′-mode bound.

- arXiv:2610.02625 has one version (v1).
- Its one citer found, Leonardo A. M. Souza, Enrico Russo, Gerardo Adesso and Rosario Lo Franco, *Fisher-Efficiency Optimization of Multimode Gaussian Measurements*, [arXiv:2611.39052v1](https://arxiv.org/abs/2611.39052v1), has no N′-mode bound.
- Javier Navarro, Simon Morelli, Mikel Sanz and Mohammad Mehboudi, *On super additivity of Fisher information in fully Gaussian metrology*, [arXiv:2512.20534](https://arxiv.org/abs/2512.20534), has the 1 + √2 threshold but no multi-mode bound.
- OpenAlex was not checked.

## Credit

The statement, its setting, and the two- and three-mode results are due to Jiaxin Liu, Zuoxian Wang and Danyue Ma. GPT-6.2 Astra (OpenAI) found the proof in run x009-r1 of the cross-field conjectures experiment, on a statement a person wrote from the rendered pages. An independent referee, Claude Fable 5.2 (Anthropic), checked it by hand and numerically. The Lean proof was written with Claude Opus 5.5 (Anthropic), and GPT-6.2 Astra (OpenAI) reviewed the faithfulness of its formal statement. Not refereed.

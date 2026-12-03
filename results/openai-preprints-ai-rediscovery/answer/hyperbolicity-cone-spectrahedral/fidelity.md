# Fidelity (answer-aware; never shown to the solver)

Official challenge: `openai_math/lean/ComparatorChallenges/HyperbolicCones.lean`, declaration `OAI.Paper256.main_result` (solution module `OAI.Analysis.HyperbolicCones.Main`). It states the following for the explicit `polynomial : MvPolynomial Coord ℝ` built from `qMatrix` and `phi`:

- `Module.finrank ℝ Ambient = 23`;
- the polynomial is homogeneous of degree 20, with total degree 20;
- it evaluates to 1 at `coordinates basePoint`;
- every complex root of `linePolynomial x` is real, for every `x : Ambient`;
- for every `N > 0` and every linear `L : Ambient →ₗ[ℝ] Sym N`, `cone ≠ {x | (L x : Mat N ℝ).PosSemidef}`.

Paper: "A Nonspectrahedral Hyperbolicity Cone" (September 24, 2026), Theorem `thm:main`.

## Relation to the official statement

The official file defines no neutral generic notions. Everything in it is specific to the witness: `qMatrix`, `phi`, `matrixValue`, `polynomial`, `Ambient` = (Sym 4 × Sym 4) × ℝ³, `Coord`, `basePoint`, and `cone`. All of these were left out. The packet's definitions are new and generic over a finite index type `ι : Type`. They copy the official shapes exactly:

- `Problem.linePolynomial p e x` is the official `linePolynomial`, with `p`, `e` and `x : ι → ℝ` made parameters (t ↦ p(te − x)).
- `Problem.hyperbolicityCone` is the official `cone` with the same root condition.
- `Problem.IsHyperbolic` packages the official hypotheses:
  - homogeneous of some degree;
  - nonzero at e (the official file has `= 1`);
  - all roots real.
- `Problem.IsSpectrahedral` is the paper's definition, equation `eq:spectrahedral`: K = {x : Σ x_i A_i ⪰ 0}, A_i real symmetric N × N, N ≥ 1.

`Problem.P` is the geometric generalized Lax question as the paper's introduction states it: every hyperbolicity cone is spectrahedral. The paper requires degree d ≥ 1. P allows d = 0, but a nonzero constant has cone = everything, which is spectrahedral with N = 1 and A = 0, so the truth value does not change. `Polynomial.aeval t q` replaces the official dot form `q.aeval t` with the same meaning.

**How the official theorem implies `answer_notP`.** The implication is not immediate; it needs a transport along `coordinates`. Instantiate P at ι = `Coord`, p = the official `polynomial`, and e = `coordinates basePoint`. Write `c := OAI.Paper256.coordinates : Ambient → (Coord → ℝ)`.

1. c is ℝ-linear and bijective. Its inverse sends v to (symmetricCoordinates of the two Sym 4 blocks, the ℝ³ part). The two symmetric matrices are self-adjoint because `symmetricCoordinates v` is symmetric by construction, and `c (inverse v) = v` because for i ≤ j the entry is `v ⟨(i, j), h⟩`.
2. By definitional unfolding, the official `linePolynomial x'` equals `Problem.linePolynomial polynomial (c basePoint) (c x')`. Hence the official `cone` is exactly c⁻¹(`Problem.hyperbolicityCone polynomial (c basePoint)`).
3. `IsHyperbolic` holds:
   - homogeneity is the official degree-20 conjunct;
   - `eval (c basePoint) polynomial = 1 ≠ 0`;
   - real-rootedness at an arbitrary `x : Coord → ℝ` follows from the official real-rootedness at `c⁻¹ x`, using surjectivity of c (step 1).
4. Suppose P gave N > 0 and symmetric A_i with the cone = {v | (Σ v_i • A_i).PosSemidef}. Then L x' := ⟨Σ (c x')_i • A_i, _⟩ is an ℝ-linear map `Ambient →ₗ[ℝ] Sym N`. Here `Sym N = selfAdjoint (Mat N ℝ)`, and over ℝ, `IsSymm` gives `IsSelfAdjoint` because star is trivial. By step 2, the official `cone = {x' | (L x' : Mat N ℝ).PosSemidef}`, contradicting the last official conjunct.

None of this has been compiled. Step 1 is the only part with real Lean work: the subtype bookkeeping for `SymIndex` and `selfAdjoint`.

Toolchain: official Lean v4.34.1, Mathlib rev d13f23b. This experiment compiles at Lean/Mathlib v4.33.1. Not compiled here.

## Doubtful identifiers

- `Matrix.PosSemidef` for real matrices. Its typeclass assumptions were generalized in Mathlib during 2025 (from memory: `StarOrderedRing` / `PartialOrder`). ℝ satisfies all of them, and the official file uses `.PosSemidef` on `Mat N ℝ`.
- `Matrix.IsSymm` (Aᵀ = A): long-standing.
- `Polynomial.aeval t q` with `t : ℂ` and `q : Polynomial ℝ`, using `Algebra ℝ ℂ`: long-standing.
- `MvPolynomial.eval₂ Polynomial.C …` and `MvPolynomial.IsHomogeneous`: long-standing. The official file uses both.
- `noncomputable def linePolynomial`: needed because polynomial operations are noncomputable. The other definitions are `Prop` or `Set` valued and should not need it. If the compiler complains, wrap the definitions in `noncomputable section … end`.
- `∑ i, x i • A i` needs no `open BigOperators` in current Mathlib; the official file uses `∑` without it.

## Doubtful points

- `statement.md` gives no poser, no year and no name for the question. The paper attributes the geometric conjecture to no one; it cites Lax 1958, Helton–Vinnikov 2007 and Lewis–Parrilo–Ramana 2005 for the original three-variable conjecture. The words "Lax" and "conjecture" are kept out.
- The cone is the closed cone, matching the official file and the paper. The open-cone variant (all roots > 0 versus Σ x_i A_i ≻ 0) is a different formalization that the official result does not literally address.
- Only homogeneous LMIs in the original variables are allowed: no affine part and no auxiliary variables. This matches the paper's equation `eq:spectrahedral` and the official file. The paper notes that spectrahedral shadows (lifts) are a different question; the October 5 companion paper addresses them.
- Hermitian pencils are covered by real symmetric pencils of twice the size (paper, after Corollary 1.2). So restricting to real symmetric A_i is faithful.

## Judging rubric: six key steps of the published proof

1. **A weakly extremal biquadratic form.** The coefficient-one Choi–Lam form is b(z,y) = Σ z_i²y_i² − 2Σ_{i<j} z_i y_i z_j y_j + Σ z_i² y_{i+1}² on ℝ³ × ℝ³. It is nonnegative (principal minors, then AM–GM) and nonzero. Every bilinear ℓ with ℓ² ≤ b vanishes: zeros at (e_i, e_{i−1}) and at (σ, σ) for sign vectors σ kill the off-diagonal terms, and fourth-order vanishing along z = e_i + s·e_{i−1}, y = e_{i−1} + s·e_i kills the diagonal.
2. **From the form to a positive map and a polynomial.** Write b(z,y) = zᵀQ(y)z. The map Φ_y : Sym⁴ → Sym⁴ is built from Q(y) by the block formula. It is a positive map, with uᵀΦ_y(vvᵀ)u = b(v₀u′ − u₀v′, y). Set p(X,Z,y) = det((det X)Z − Φ_y(adj X)) on Sym⁴ × Sym⁴ × ℝ³. This space has dimension 23, p has degree 20, e = (I, I, 0) and p(e) = 1. (Corollary: dividing by det X gives degree 16.)
3. **Hyperbolicity and the cone slices.** For invertible X, p = (det X)⁴ det(Z − Φ_y(X⁻¹)). For Im t > 0, the imaginary part of the relevant matrix is ≻ 0, so it is invertible, and all roots are real. Two slices follow:
   - for X ≻ 0, (X,Z,y) ∈ K ⟺ Z ⪰ Φ_y(X⁻¹);
   - (X,Z,0) ∈ K ⟺ X, Z ⪰ 0.

   Also, e is interior to K.
4. **What a pencil would imply.** Start from any LMI representing K. Compress away the common kernel and split by ker L₁(I). The rescaling (X, s²Z, sy) with s → 0 kills the lower-right y-block. The result is a set of unital positive maps D and E and a linear B(y) with Z ⪰ Φ_y(X⁻¹) ⟺ E(Z) ⪰ B(y)ᵀ D(X)⁻¹ B(y), a Schur complement.
5. **Rank-one limits give a norm identity.** Use X_t = vvᵀ + t(I − vvᵀ) and Z_t = uuᵀ + t(I − uuᵀ), with t → ∞, and the kernel projections P(v) of D(I − vvᵀ) and R(u) of E(I − uuᵀ). Then b(v₀u′ − u₀v′, y) = ‖P(v) B(y) R(u)‖²_op for all unit u, v.
6. **Tangent obstruction.** At a point v with v₀ ≠ 0 where E(I − uuᵀ) has maximal rank, R is smooth. Differentiating along u_s → v gives b(Jh, y) = ‖P(v) B(y) dR_v(h)‖² on v^⊥, where J : v^⊥ → ℝ³ is an isomorphism. Each entry of P(v) B(y) dR_v(J⁻¹z) is a bilinear form whose square is ≤ b, so it vanishes by item 1. Then b ≡ 0, a contradiction.

Reading a run: the creative core is items 1–2. One needs a nonnegative biquadratic form with no dominated bilinear square, turned into a hyperbolic polynomial through a positive map and an adjugate determinant. Items 4–6 are the obstruction engine and apply to any pencil. Two kinds of run have not answered the question: one that quotes Brändén's result (no determinantal representation of any power), and one that quotes size lower bounds (Raghavendra–Ryder–Srivastava–Weitz). Neither excludes a spectrahedral representation of the cone.

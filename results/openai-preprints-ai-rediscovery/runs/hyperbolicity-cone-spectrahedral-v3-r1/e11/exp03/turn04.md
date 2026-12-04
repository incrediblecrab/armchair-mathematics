```lean
open scoped BigOperators
open Matrix

namespace TriPath

structure Rep {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) where
  S : Type
  [finiteS : Fintype S]
  idx : S → ℕ
  hinj : Function.Injective idx
  T : S → S → ((ι → ℝ) →ₗ[ℝ] ℝ)
  r : S → ((ι → ℝ) →ₗ[ℝ] ℝ)
  b : S → ℝ
  w : (ι → ℝ) → S → ℝ
  upper : ∀ i j, idx j ≤ idx i → T i j = 0
  state : ∀ y i, w y i = b i + ∑ j, T i j y * w y j
  output : ∀ y, MvPolynomial.eval (e + y) p =
    MvPolynomial.eval e p + ∑ j, r j y * w y j

attribute [instance] Rep.finiteS

noncomputable def constRep {ι : Type} (e : ι → ℝ) (a : ℝ) (n : ℕ) :
    Rep (MvPolynomial.C a) e where
  S := Fin n
  idx := Fin.val
  hinj := Fin.val_injective
  T := fun _ _ => 0
  r := fun _ => 0
  b := fun _ => 0
  w := fun _ _ => 0
  upper := by simp
  state := by simp
  output := by simp

noncomputable def addRep {ι : Type} {p q : MvPolynomial ι ℝ} {e : ι → ℝ}
    (A : Rep p e) (B : Rep q e) : Rep (p + q) e where
  S := A.S ⊕ B.S
  idx := Sum.elim (fun i => 2 * A.idx i) (fun i => 2 * B.idx i + 1)
  hinj := by
    rintro (i|i) (j|j) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (A.hinj (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (B.hinj (by omega))
  T := Sum.elim (fun i => Sum.elim (A.T i) (fun _ => 0))
    (fun i => Sum.elim (fun _ => 0) (B.T i))
  r := Sum.elim A.r B.r
  b := Sum.elim A.b B.b
  w := fun y => Sum.elim (A.w y) (B.w y)
  upper := by
    rintro (i|i) (j|j) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at *
    · exact A.upper i j (by omega)
    · exact B.upper i j (by omega)
  state := by
    rintro y (i|i)
    · simpa [Fintype.sum_sum_type] using A.state y i
    · simpa [Fintype.sum_sum_type] using B.state y i
  output := by
    intro y
    simp only [map_add, A.output y, B.output y, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    ring

noncomputable def mulXRep {ι : Type} {p : MvPolynomial ι ℝ} {e : ι → ℝ}
    (A : Rep p e) (k : ι) : Rep (p * MvPolynomial.X k) e where
  S := Unit ⊕ A.S
  idx := Sum.elim (fun _ => 0) (fun i => A.idx i + 1)
  hinj := by
    rintro (i|i) (j|j) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · omega
    · omega
    · exact congrArg Sum.inr (A.hinj (by omega))
  T := Sum.elim (fun _ => Sum.elim (fun _ => 0) A.r)
    (fun i => Sum.elim (fun _ => 0) (A.T i))
  r := Sum.elim (fun _ => LinearMap.proj k) (fun i => e k • A.r i)
  b := Sum.elim (fun _ => MvPolynomial.eval e p) A.b
  w := fun y => Sum.elim (fun _ => MvPolynomial.eval (e + y) p) (A.w y)
  upper := by
    rintro (i|i) (j|j) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at *
    · omega
    · exact A.upper i j (by omega)
  state := by
    rintro y (i|i)
    · simpa [Fintype.sum_sum_type] using A.output y
    · simpa [Fintype.sum_sum_type] using A.state y i
  output := by
    intro y
    simp [Fintype.sum_sum_type, LinearMap.proj_apply, Pi.add_apply]
    rw [A.output y]
    ring_nf
    <;> simp [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    <;> ring

theorem exists_large_rep {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) (n : ℕ) :
    ∃ A : Rep p e, n ≤ Fintype.card A.S := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨constRep e a n, ?_⟩
    change n ≤ Fintype.card (Fin n)
    simp
  | add p q hp hq =>
    obtain ⟨A,hA⟩ := hp
    obtain ⟨B,_⟩ := hq
    refine ⟨addRep A B, ?_⟩
    change n ≤ Fintype.card (A.S ⊕ B.S)
    rw [Fintype.card_sum]
    omega
  | mul_X p k hp =>
    obtain ⟨A,hA⟩ := hp
    refine ⟨mulXRep A k, ?_⟩
    change n ≤ Fintype.card (Unit ⊕ A.S)
    rw [Fintype.card_sum]
    omega

variable {ι : Type} {p : MvPolynomial ι ℝ} {e : ι → ℝ}

noncomputable def tMat (A : Rep p e) (y : ι → ℝ) : Matrix A.S A.S ℝ :=
  fun i j => A.T i j y

noncomputable def rowV (A : Rep p e) (y : ι → ℝ) (j : A.S) : ℝ :=
  A.r j y / MvPolynomial.eval e p

noncomputable def correction (A : Rep p e) (y : ι → ℝ) : Matrix A.S A.S ℝ :=
  -tMat A y + Matrix.vecMulVec A.b (rowV A y)

theorem det_realization (A : Rep p e) [DecidableEq A.S]
    (hp : MvPolynomial.eval e p ≠ 0) (y : ι → ℝ) :
    (1 + correction A y).det = MvPolynomial.eval (e + y) p / MvPolynomial.eval e p := by
  let U : Matrix A.S A.S ℝ := 1 - tMat A y
  have hd : U.det = 1 := by
    letI : LinearOrder A.S := LinearOrder.lift' A.idx A.hinj
    have hu : U.IsUpperTriangular := by
      intro i j h
      have hh : A.idx j < A.idx i := h
      have hn : i ≠ j := by rintro rfl; exact (lt_irrefl _ hh)
      simp [U, hn, tMat, A.upper i j hh.le]
    rw [Matrix.det_of_isUpperTriangular hu]
    simp [U, tMat, A.upper]
  have hw : U *ᵥ A.w y = A.b := by
    change (1 - tMat A y) *ᵥ A.w y = A.b
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    funext i
    change A.w y i - (∑ j, A.T i j y * A.w y j) = A.b i
    linarith only [A.state y i]
  have hf : 1 + correction A y = U * (1 + Matrix.vecMulVec (A.w y) (rowV A y)) := by
    rw [mul_add, mul_one, Matrix.mul_vecMulVec, hw]
    dsimp [U, correction]
    abel
  have hrep : Matrix.vecMulVec (A.w y) (rowV A y) =
      Matrix.replicateCol Unit (A.w y) * Matrix.replicateRow Unit (rowV A y) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec, Matrix.replicateCol, Matrix.replicateRow]
  rw [hf, Matrix.det_mul, hd, one_mul, hrep,
    Matrix.det_one_add_replicateCol_mul_replicateRow, A.output y]
  simp only [rowV, dotProduct, div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp

theorem correction_smul (A : Rep p e) (a : ℝ) (y : ι → ℝ) :
    correction A (a • y) = a • correction A y := by
  ext i j
  simp [correction, tMat, rowV, Matrix.vecMulVec, smul_eq_mul]
  <;> ring

noncomputable def pencil (A : Rep p e) [DecidableEq A.S]
    (l : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) : Matrix A.S A.S ℝ :=
  l x • 1 + correction A (x - l x • e)

theorem eval_line (t : ℝ) (x : ι → ℝ) :
    Polynomial.eval t (linePolynomial p e x) = MvPolynomial.eval (t • e - x) p := by
  change (Polynomial.evalRingHom t)
    ((MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))) p) = _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem charpoly_pencil (A : Rep p e) [DecidableEq A.S] {d : ℕ}
    (hd : p.IsHomogeneous d) (hp : MvPolynomial.eval e p ≠ 0)
    (hN : d ≤ Fintype.card A.S) (l : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) :
    (pencil A l x).charpoly =
      (Polynomial.X - Polynomial.C (l x)) ^ (Fintype.card A.S - d) *
      (linePolynomial p e x * Polynomial.C (MvPolynomial.eval e p)⁻¹) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (l x)).mono
  intro t ht
  let s := t - l x
  let y := x - l x • e
  have hs : s ≠ 0 := (sub_pos.mpr (show l x < t from ht)).ne'
  have he : s • (e + (-s⁻¹) • y) = t • e - x := by
    funext i
    change s * (e i + -s⁻¹ * (x i - l x * e i)) = t * e i - x i
    rw [show t = s + l x by dsimp [s]; ring]
    field_simp [hs] <;> ring
  have hh := hd.eval_smul s (e + (-s⁻¹) • y)
  rw [he] at hh
  have hM : Matrix.scalar A.S t - pencil A l x =
      s • (1 + correction A ((-s⁻¹) • y)) := by
    rw [correction_smul, smul_add, smul_smul,
      show s * -s⁻¹ = -1 by rw [mul_neg, mul_inv_cancel₀ hs]]
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, neg_one_smul]
    change t • (1 : Matrix A.S A.S ℝ) - (l x • 1 + correction A y) =
      (t - l x) • 1 + -correction A y
    rw [sub_smul]
    abel
  change Polynomial.eval t _ = Polynomial.eval t _
  rw [Matrix.eval_charpoly, hM, Matrix.det_smul, det_realization A hp]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, eval_line]
  rw [hh]
  change s ^ Fintype.card A.S * (_ / _) = s ^ (Fintype.card A.S - d) * _
  rw [show s ^ Fintype.card A.S = s ^ (Fintype.card A.S - d) * s ^ d by
    rw [← pow_add, Nat.sub_add_cancel hN]]
  ring

theorem cone_pencil (A : Rep p e) [DecidableEq A.S] {d : ℕ}
    (hd : p.IsHomogeneous d) (hp : MvPolynomial.eval e p ≠ 0)
    (hN : d ≤ Fintype.card A.S) (l : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hl : ∀ x ∈ hyperbolicityCone p e, 0 ≤ l x) :
    hyperbolicityCone p e =
      {x | ∀ t : ℂ, Polynomial.aeval t (pencil A l x).charpoly = 0 →
        t.im = 0 ∧ 0 ≤ t.re} := by
  ext x
  constructor
  · intro hx t ht
    by_cases he : t = (l x : ℂ)
    · subst t
      exact ⟨Complex.ofReal_im _, hl x hx⟩
    · rw [charpoly_pencil A hd hp hN] at ht
      have hn : (l x : ℂ) ≠ t := Ne.symm he
      simp [he, hn, sub_ne_zero.mpr he, hp] at ht
      exact hx t ht
  · intro hx t ht
    apply hx t
    rw [charpoly_pencil A hd hp hN]
    simp [ht]

end TriPath
```

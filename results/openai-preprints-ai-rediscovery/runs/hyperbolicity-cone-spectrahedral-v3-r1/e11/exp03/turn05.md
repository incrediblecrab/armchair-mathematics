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

theorem correction_add (A : Rep p e) (x y : ι → ℝ) :
    correction A (x + y) = correction A x + correction A y := by
  ext i j
  simp [correction, tMat, rowV, Matrix.vecMulVec, add_div, mul_add]
  <;> ring

noncomputable def pencil (A : Rep p e) [DecidableEq A.S]
    (l : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) : Matrix A.S A.S ℝ :=
  l x • 1 + correction A (x - l x • e)

theorem eval_line (t : ℝ) (x : ι → ℝ) :
    Polynomial.eval t (linePolynomial p e x) = MvPolynomial.eval (t • e - x) p := by
  change (Polynomial.evalRingHom t) (MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)) p) = _
  rw [MvPolynomial.eval₂_comp_left]
  have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
    apply RingHom.ext
    intro a
    change Polynomial.eval t (Polynomial.C a) = a
    simp
  have hx : (fun i => (Polynomial.evalRingHom t)
      (Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))) = t • e - x := by
    funext i
    change Polynomial.eval t _ = t * e i - x i
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, mul_comm]
  rw [hc]
  exact congrArg (fun z : ι → ℝ => MvPolynomial.eval₂ (RingHom.id ℝ) z p) hx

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
      simp [sub_ne_zero.mpr he, hp] at ht
      exact hx t ht
  · intro hx t ht
    apply hx t
    rw [charpoly_pencil A hd hp hN]
    simp [ht]

theorem real_roots_pencil (A : Rep p e) [DecidableEq A.S] {d : ℕ}
    (hd : p.IsHomogeneous d) (hp : MvPolynomial.eval e p ≠ 0)
    (hN : d ≤ Fintype.card A.S) (l : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hr : ∀ x t, Polynomial.aeval (t : ℂ) (linePolynomial p e x) = 0 → t.im = 0)
    (x : ι → ℝ) (t : ℂ) (ht : Polynomial.aeval t (pencil A l x).charpoly = 0) :
    t.im = 0 := by
  by_cases he : t = (l x : ℂ)
  · simp [he]
  · apply hr x t
    rw [charpoly_pencil A hd hp hN] at ht
    simpa [sub_ne_zero.mpr he, hp] using ht

theorem mixed_cubic (t z u v : ℝ) :
    (!![t-z, v, -u; 0, t-z, u+v; -u, v, t-z] : Matrix (Fin 3) (Fin 3) ℝ).det =
    (t-z+u)*(t-z+v)*(t-z-u-v) := by
  simp [Matrix.det_fin_three] <;> ring

noncomputable def mean (A : Rep p e) (d : ℕ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := (correction A x).trace / d
  map_add' x y := by rw [correction_add, Matrix.trace_add, add_div]
  map_smul' a x := by
    rw [correction_smul, Matrix.trace_smul]
    change (a * _) / _ = a * (_ / _)
    ring

private theorem complex_trace_roots {S : Type} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) :
    (M.trace : ℂ) = (M.charpoly.map (algebraMap ℝ ℂ)).roots.sum := by
  let f := algebraMap ℝ ℂ
  let B := M.map f
  have hc : M.charpoly.map f = B.charpoly := by
    dsimp only [B]
    first
    | exact Matrix.charpoly_map _ _
    | exact (Matrix.charpoly_map _ _).symm
    | exact RingHom.map_charpoly _ _
    | exact (RingHom.map_charpoly _ _).symm
    | exact?
    | symm; exact?
  have ht : B.trace = f M.trace := by
    simp [B, Matrix.trace, Matrix.diag]
  change f M.trace = _
  rw [← ht, hc]
  have hs : B.charpoly.Splits := IsAlgClosed.splits _
  first
  | exact Matrix.trace_eq_sum_roots_charpoly_of_splits _ hs
  | exact Matrix.trace_eq_sum_roots_charpoly_of_splits hs
  | exact Matrix.trace_eq_sum_roots_charpoly _
  | exact?

private theorem re_sum_nonneg (m : Multiset ℂ) (h : ∀ t ∈ m, 0 ≤ t.re) :
    0 ≤ m.sum.re := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons z m ih =>
    rw [Multiset.sum_cons, Complex.add_re]
    exact add_nonneg (h z (by simp)) (ih fun t ht => h t (by simp [ht]))

theorem mean_nonneg (A : Rep p e) [DecidableEq A.S] {d : ℕ}
    (hd : p.IsHomogeneous d) (hp : MvPolynomial.eval e p ≠ 0)
    (hN : d ≤ Fintype.card A.S) (x : ι → ℝ) (hx : x ∈ hyperbolicityCone p e) :
    0 ≤ mean A d x := by
  change 0 ≤ (correction A x).trace / (d : ℝ)
  apply div_nonneg _ (Nat.cast_nonneg _)
  have he := cone_pencil A hd hp hN 0 (by simp)
  rw [he] at hx
  have hroot (t : ℂ) (ht : Polynomial.aeval t (correction A x).charpoly = 0) :
      0 ≤ t.re := (hx t (by simpa [pencil] using ht)).2
  rw [← Complex.ofReal_re (correction A x).trace, complex_trace_roots]
  apply re_sum_nonneg
  intro t ht
  apply hroot
  have hz : Polynomial.eval t ((correction A x).charpoly.map (algebraMap ℝ ℂ)) = 0 :=
    Polynomial.isRoot_of_mem_roots ht
  simpa only [Polynomial.eval_map, Polynomial.aeval_def] using hz

theorem mean_e (A : Rep p e) [DecidableEq A.S] {d : ℕ}
    (hd : p.IsHomogeneous d) (hp : MvPolynomial.eval e p ≠ 0)
    (hN : d ≤ Fintype.card A.S) (hd0 : 0 < d) : mean A d e = 1 := by
  have hv : linePolynomial p e e =
      (Polynomial.X - Polynomial.C 1)^d * Polynomial.C (MvPolynomial.eval e p) := by
    apply Polynomial.funext
    intro t
    rw [eval_line, show t • e - e = (t-1) • e by rw [sub_smul, one_smul], hd.eval_smul]
    simp
  have hn : linePolynomial p e e * Polynomial.C (MvPolynomial.eval e p)⁻¹ =
      (Polynomial.X - Polynomial.C 1)^d := by
    rw [hv, mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hp, Polynomial.C_1, mul_one]
  have hchar : (correction A e).charpoly =
      Polynomial.X^(Fintype.card A.S - d) * (Polynomial.X - Polynomial.C 1)^d := by
    simpa [pencil, hn] using charpoly_pencil A hd hp hN 0 e
  have ht := complex_trace_roots (correction A e)
  rw [hchar] at ht
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, map_one] at ht
  have hne : (Polynomial.X : Polynomial ℂ)^(Fintype.card A.S - d) *
      (Polynomial.X - Polynomial.C 1)^d ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
  rw [Polynomial.roots_mul hne] at ht
  have htrace : ((correction A e).trace : ℂ) = (d : ℂ) := by
    simpa [Polynomial.roots_pow] using ht
  have htR : (correction A e).trace = (d : ℝ) := by exact_mod_cast htrace
  change (correction A e).trace / (d : ℝ) = 1
  rw [htR, div_self (by exact_mod_cast hd0.ne')]

end TriPath
```

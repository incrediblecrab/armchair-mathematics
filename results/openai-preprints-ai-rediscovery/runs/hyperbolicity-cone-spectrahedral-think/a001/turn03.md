```lean
open Matrix

private theorem pencil_aeval_shift {ι : Type} (p : MvPolynomial ι ℝ)
    (e x : ι → ℝ) (c : ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial p e (fun i => x i + c * e i)) =
      Polynomial.aeval (t - (c : ℂ)) (linePolynomial p e x) := by
  induction p using MvPolynomial.induction_on
  · simp [linePolynomial]
  · rename_i p q hp hq
    simp only [linePolynomial, MvPolynomial.eval₂_add, map_add] at hp hq ⊢
    rw [hp, hq]
  · rename_i p i hp
    simp only [linePolynomial, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X] at hp ⊢
    rw [hp]
    refine congrArg
      (fun z : ℂ => Polynomial.aeval (t - (c : ℂ)) (linePolynomial p e x) * z) ?_
    change (e i : ℂ) * t - ((x i + c * e i : ℝ) : ℂ) =
      (e i : ℂ) * (t - (c : ℂ)) - (x i : ℂ)
    push_cast
    ring

theorem hyperbolicityCone_eventual_shift {ι : Type} {p : MvPolynomial ι ℝ}
    {e : ι → ℝ} (h : IsHyperbolic p e) (x : ι → ℝ) :
    ∃ R : ℝ, ∀ c ≥ R, x + c • e ∈ hyperbolicityCone p e := by
  classical
  let q := (linePolynomial p e x).map (algebraMap ℝ ℂ)
  have heval (t : ℂ) : q.eval t = Polynomial.aeval t (linePolynomial p e x) := by
    simp [q, Polynomial.eval_map, Polynomial.aeval_def]
  have hn : q ≠ 0 := by
    intro hz
    have hi := h.2.2 x Complex.I (by rw [← heval, hz]; simp)
    simp at hi
  refine ⟨∑ z ∈ q.roots.toFinset, |z.re|, ?_⟩
  intro c hc t ht
  change Polynomial.aeval t (linePolynomial p e (fun i => x i + c * e i)) = 0 at ht
  rw [pencil_aeval_shift] at ht
  have hr : t - (c : ℂ) ∈ q.roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hn).mpr
    change q.eval _ = 0
    rw [heval]
    exact ht
  have hb := Finset.single_le_sum (f := fun z : ℂ => |z.re|)
    (fun z _ => abs_nonneg _) hr
  have hl := neg_abs_le ((t - (c : ℂ)).re)
  have hi := h.2.2 x _ ht
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at hi
  simp only [Complex.sub_re, Complex.ofReal_re] at hl hb
  exact ⟨hi, by linarith⟩

theorem hyperbolic_pencil_common_kernel {ι n : Type} [Fintype n]
    {p : MvPolynomial ι ℝ} {e : ι → ℝ} (h : IsHyperbolic p e)
    (L : (ι → ℝ) →ₗ[ℝ] Matrix n n ℝ)
    (hL : ∀ y ∈ hyperbolicityCone p e, (L y).PosSemidef)
    (v : n → ℝ) (hv : (L e) *ᵥ v = 0) (x : ι → ℝ) :
    (L x) *ᵥ v = 0 := by
  classical
  obtain ⟨b, hb⟩ := hyperbolicityCone_eventual_shift h x
  obtain ⟨c, hc⟩ := hyperbolicityCone_eventual_shift h (-x)
  have hP : (L x + b • L e).PosSemidef := by
    simpa using hL _ (hb b le_rfl)
  have hQ : (-L x + c • L e).PosSemidef := by
    simpa using hL _ (hc c le_rfl)
  have hf : (L x + b • L e) *ᵥ v = L x *ᵥ v := by
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, hv]
  have hg : (-L x + c • L e) *ᵥ v = -(L x *ᵥ v) := by
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, hv]
  have h₁ := hP.dotProduct_mulVec_nonneg v
  have h₂ := hQ.dotProduct_mulVec_nonneg v
  rw [hg] at h₂
  have hle : 0 ≤ -(star v ⬝ᵥ (L x *ᵥ v)) := by
    simpa [dotProduct] using h₂
  have hz : star v ⬝ᵥ ((L x + b • L e) *ᵥ v) = 0 := by
    rw [hf] at h₁ ⊢
    linarith
  rw [← hf]
  exact hP.dotProduct_mulVec_zero_iff.mp hz

private theorem pencil_kernel_coordinates {n : Type} [Fintype n] (H : Matrix n n ℝ) :
    ∃ (m : ℕ) (C : Matrix n (Fin m) ℝ) (D : Matrix (Fin m) n ℝ),
      D * C = 1 ∧ ∀ v, D *ᵥ v = 0 ↔ H *ᵥ v = 0 := by
  classical
  let T : (n → ℝ) →ₗ[ℝ] (n → ℝ) := Matrix.toLin' H
  let m := Module.finrank ℝ (LinearMap.range T)
  let b := Module.finBasis ℝ (LinearMap.range T)
  let d : (n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := b.equivFun.toLinearMap.comp T.rangeRestrict
  have hd : Function.Surjective d := by
    intro w
    obtain ⟨v, hv⟩ := (b.equivFun.symm w).property
    refine ⟨v, ?_⟩
    change b.equivFun (T.rangeRestrict v) = w
    rw [show T.rangeRestrict v = b.equivFun.symm w from Subtype.ext hv]
    exact b.equivFun.apply_symm_apply w
  let D := LinearMap.toMatrix' d
  have hD (v : n → ℝ) : D *ᵥ v = d v := by
    change (Matrix.toLin' (LinearMap.toMatrix' d)) v = d v
    simp
  let c (j : Fin m) := (hd (fun i => (1 : Matrix (Fin m) (Fin m) ℝ) i j)).choose
  let C : Matrix n (Fin m) ℝ := fun i j => c j i
  refine ⟨m, C, D, ?_, ?_⟩
  · ext i j
    change (D *ᵥ c j) i = _
    rw [hD]
    exact congrFun (hd (fun k => (1 : Matrix (Fin m) (Fin m) ℝ) k j)).choose_spec i
  · intro v
    rw [hD]
    change b.equivFun (T.rangeRestrict v) = 0 ↔ H *ᵥ v = 0
    constructor
    · intro hz
      have hv : T.rangeRestrict v = 0 := b.equivFun.injective (by simpa only [map_zero] using hz)
      exact congrArg (fun y : LinearMap.range T => (y : n → ℝ)) hv
    · intro hz
      have hv : T.rangeRestrict v = 0 := Subtype.ext hz
      rw [hv, map_zero]

private theorem pencil_congruence_psd {n k : Type} [Fintype n] [Fintype k]
    {M : Matrix n n ℝ} (h : M.PosSemidef) (B : Matrix n k ℝ) :
    (B.transpose * M * B).PosSemidef := by
  have ht : B.conjTranspose = B.transpose := by ext i j; simp
  rw [← ht]
  exact h.conjTranspose_mul_mul_same B

/-- Compress a symmetric pencil without changing its PSD locus anywhere.
The compressed determinant is nonzero at the hyperbolicity direction, even
when the original determinant vanishes identically. Size zero is allowed
here: it is the compression of an identically zero pencil. -/
theorem hyperbolic_pencil_regular_compression {ι n : Type} [Fintype n]
    {p : MvPolynomial ι ℝ} {e : ι → ℝ} (h : IsHyperbolic p e)
    (L : (ι → ℝ) →ₗ[ℝ] Matrix n n ℝ)
    (hS : ∀ x, (L x).IsSymm)
    (hL : ∀ y ∈ hyperbolicityCone p e, (L y).PosSemidef) :
    ∃ (m : ℕ) (C : Matrix n (Fin m) ℝ),
      (C.transpose * L e * C).det ≠ 0 ∧
      ∀ x, (C.transpose * L x * C).PosSemidef ↔ (L x).PosSemidef := by
  classical
  obtain ⟨m, C, D, hDC, hker⟩ := pencil_kernel_coordinates (L e)
  have hr (x : ι → ℝ) : L x * (C * D) = L x := by
    have hd0 : D * (C * D - 1) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hDC, Matrix.one_mul, Matrix.mul_one, sub_self]
    ext i j
    let v : n → ℝ := fun k => (C * D - 1) k j
    have hdv : D *ᵥ v = 0 := by
      funext k
      exact congrFun (congrFun hd0 k) j
    have hxv := hyperbolic_pencil_common_kernel h L hL v ((hker v).1 hdv) x
    have hh : (L x * (C * D - 1)) i j = 0 := congrFun hxv i
    simpa only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, sub_eq_zero] using hh
  have hl (x : ι → ℝ) : (C * D).transpose * L x = L x := by
    simpa only [Matrix.transpose_mul, show (L x).transpose = L x from hS x]
      using congrArg Matrix.transpose (hr x)
  refine ⟨m, C, ?_, ?_⟩
  · intro hz
    obtain ⟨v, hv, hzv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hec : D.transpose * (C.transpose * L e * C) = L e * C := by
      calc
        _ = ((C * D).transpose * L e) * C := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hl]
    have hh := congrArg (fun w : Fin m → ℝ => D.transpose *ᵥ w) hzv
    have hecv : L e *ᵥ (C *ᵥ v) = 0 := by
      simpa only [Matrix.mulVec_mulVec, hec, Matrix.mulVec_zero] using hh
    apply hv
    simpa only [Matrix.mulVec_mulVec, hDC, Matrix.one_mulVec] using (hker _).2 hecv
  · intro x
    have back : D.transpose * (C.transpose * L x * C) * D = L x := by
      calc
        _ = (C * D).transpose * (L x * (C * D)) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hr, hl]
    constructor
    · intro hp
      simpa only [back] using pencil_congruence_psd hp D
    · intro hp
      exact pencil_congruence_psd hp C
```

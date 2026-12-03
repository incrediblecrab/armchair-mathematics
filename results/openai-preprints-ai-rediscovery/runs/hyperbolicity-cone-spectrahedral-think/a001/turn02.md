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
    simp only [map_add, map_mul]
    push_cast
    ring

/-- The direction is an order unit. This only uses a bound on the finitely many
roots of one line polynomial; no change-of-hyperbolicity-direction theorem is needed. -/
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
    simpa using hi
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

/-- Any linear pencil PSD on the cone has its *common* kernel already at `e`.
In particular this applies also to each fixed principal subpencil of a
representation, whether or not its full determinant vanishes identically. -/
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
  have nonneg (M : Matrix n n ℝ) (hm : M.PosSemidef) :
      0 ≤ star v ⬝ᵥ (M *ᵥ v) := by
    first
    | exact hm.dotProduct_mulVec_nonneg v
    | exact hm.re_dotProduct_nonneg v
    | exact hm.2 v
    | exact?
  have h₁ := nonneg _ hP
  have h₂ := nonneg _ hQ
  rw [hg] at h₂
  have hle : 0 ≤ -(star v ⬝ᵥ (L x *ᵥ v)) := by
    simpa [dotProduct] using h₂
  have hz : star v ⬝ᵥ ((L x + b • L e) *ᵥ v) = 0 := by
    rw [hf] at h₁ ⊢
    linarith
  rw [← hf]
  first
  | exact (hP.dotProduct_mulVec_zero_iff v).mp hz
  | exact hP.dotProduct_mulVec_zero_iff.mp hz
  | exact?

theorem hyperbolic_pencil_det_ne_zero_at_direction {ι n : Type}
    [Fintype n] [DecidableEq n] {p : MvPolynomial ι ℝ} {e : ι → ℝ}
    (h : IsHyperbolic p e) (L : (ι → ℝ) →ₗ[ℝ] Matrix n n ℝ)
    (hL : ∀ y ∈ hyperbolicityCone p e, (L y).PosSemidef)
    {x : ι → ℝ} (hx : (L x).det ≠ 0) : (L e).det ≠ 0 := by
  classical
  have singular (M : Matrix n n ℝ) :
      (∃ v : n → ℝ, v ≠ 0 ∧ M *ᵥ v = 0) ↔ M.det = 0 := by
    first | exact Matrix.exists_mulVec_eq_zero_iff | exact?
  intro he
  obtain ⟨v, hv, hve⟩ := (singular _).2 he
  exact hx ((singular _).1 ⟨v, hv, hyperbolic_pencil_common_kernel h L hL v hve x⟩)
```

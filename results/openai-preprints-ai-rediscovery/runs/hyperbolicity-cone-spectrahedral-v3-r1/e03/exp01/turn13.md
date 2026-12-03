```lean
open scoped BigOperators

def hpStable {ι : Type} (p : MvPolynomial ι ℝ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval₂ Complex.ofRealHom z p ≠ 0

def hpTube {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Prop :=
  ∀ x : ι → ℝ, MvPolynomial.eval₂ Complex.ofRealHom
    (fun i => (x i : ℂ) + Complex.I * (e i : ℂ)) p ≠ 0

theorem hp_line_eval {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (z : ℂ) :
    Polynomial.aeval z (linePolynomial p e x) =
      MvPolynomial.eval₂ Complex.ofRealHom (fun i => (e i : ℂ) * z - (x i : ℂ)) p := by
  classical
  unfold linePolynomial
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  simp

theorem hp_eval_real {ι : Type} (p : MvPolynomial ι ℝ) (a : ι → ℝ) :
    MvPolynomial.eval₂ Complex.ofRealHom (fun i => (a i : ℂ)) p =
      (MvPolynomial.eval a p : ℂ) := by
  classical
  change _ = Complex.ofRealHom (MvPolynomial.eval₂ (RingHom.id _) a p)
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  simp

theorem hp_eval_complex_smul {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hd : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom (c • z) p =
      c ^ d * MvPolynomial.eval₂ Complex.ofRealHom z p := by
  classical
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hpow (s : Finset ι) : (∏ i ∈ s, c ^ m i) = c ^ (∑ i ∈ s, m i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [hi, ih, pow_add]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, hpow,
    ← hd.degree_eq_sum_deg_support hm]
  ring

theorem hp_hyperbolic_iff_tube {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hd : p.IsHomogeneous d) (e : ι → ℝ) : IsHyperbolic p e ↔ hpTube p e := by
  constructor
  · intro hh x hz
    have hroot : Polynomial.aeval Complex.I (linePolynomial p e (fun i => -x i)) = 0 := by
      simpa [hp_line_eval, mul_comm, add_comm] using hz
    have hi := hh.2.2 _ _ hroot
    norm_num at hi
  · intro ht
    refine ⟨⟨d, hd⟩, ?_, ?_⟩
    · intro he
      have hh := hp_eval_complex_smul hd Complex.I (fun i => (e i : ℂ))
      rw [hp_eval_real, he, Complex.ofReal_zero, mul_zero] at hh
      apply ht 0
      simpa [Pi.smul_apply, smul_eq_mul] using hh
    · intro x z hroot
      by_contra hn
      let v (i : ι) := (e i : ℂ) * z - (x i : ℂ)
      have hv : MvPolynomial.eval₂ Complex.ofRealHom v p = 0 :=
        (hp_line_eval p e x z).symm.trans hroot
      have h := hd.eval₂_smul Complex.ofRealHom z.im⁻¹ v
      rw [hv, mul_zero] at h
      apply ht (fun i => z.im⁻¹ * (e i * z.re - x i))
      convert h using 2
      funext i
      apply Complex.ext <;>
        simp [Pi.smul_apply, smul_eq_mul, v, Complex.mul_re, Complex.mul_im] <;>
        field_simp [hn] <;> ring

theorem hpStable_hyperbolic {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hd : p.IsHomogeneous d) (h : hpStable p) (e : ι → ℝ) (he : ∀ i, 0 < e i) :
    IsHyperbolic p e := by
  apply (hp_hyperbolic_iff_tube hd e).mpr
  intro x
  apply h
  intro i
  simpa [Complex.mul_im] using he i

theorem hp_open_of_uniform_tubes {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ)
    (ht : ∀ e : ι → ℝ, IsHyperbolic p e →
      ∃ r : ℝ, 0 < r ∧ ∀ f : ι → ℝ, ‖f - e‖ < r → hpTube p f) :
    IsOpen {e : ι → ℝ | IsHyperbolic p e} := by
  apply Metric.isOpen_iff.mpr
  intro e he
  obtain ⟨r, hr, h⟩ := ht e he
  obtain ⟨d, hd⟩ := he.1
  refine ⟨r, hr, fun f hf => (hp_hyperbolic_iff_tube hd f).mpr (h f ?_)⟩
  simpa [Metric.mem_ball, dist_eq_norm] using hf

theorem hpSpectra_zero_direction {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ)
    (hh : IsHyperbolic p 0) : IsSpectrahedral (hyperbolicityCone p 0) := by
  classical
  refine ⟨1, by decide, fun _ => 0, fun _ => rfl, ?_⟩
  ext x
  constructor
  · intro _
    change (∑ i, x i • (0 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef
    simp [Matrix.PosSemidef.zero]
  · intro _ z hz
    have hI : Polynomial.aeval Complex.I (linePolynomial p 0 x) = 0 := by
      simpa [hp_line_eval] using hz
    have h := hh.2.2 x Complex.I hI
    norm_num at h
```

```lean
open Polynomial
open scoped BigOperators

noncomputable def hpAffine {ι : Type} (p : MvPolynomial ι ℝ) (a b : ι → ℂ) :
    Polynomial ℂ :=
  MvPolynomial.eval₂ (Polynomial.C.comp Complex.ofRealHom)
    (fun i => Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)) p

theorem hpAffine_eval {ι : Type} (p : MvPolynomial ι ℝ) (a b : ι → ℂ) (z : ℂ) :
    (hpAffine p a b).eval z =
      MvPolynomial.eval₂ Complex.ofRealHom (fun i => a i * z + b i) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [hpAffine]
  | add p q hp hq =>
    simpa only [hpAffine, MvPolynomial.eval₂_add, Polynomial.eval_add] using
      congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    simp_all [hpAffine, MvPolynomial.eval₂_mul]

theorem hp_cont_coeff {U ι : Type} [TopologicalSpace U] (p : MvPolynomial ι ℝ)
    (a b : U → ι → ℂ) (ha : ∀ i, Continuous fun u => a u i)
    (hb : ∀ i, Continuous fun u => b u i) (n : ℕ) :
    Continuous fun u => (hpAffine p (a u) (b u)).coeff n := by
  classical
  induction p using MvPolynomial.induction_on generalizing n with
  | C r => simp [hpAffine, continuous_const]
  | add p q ih jh =>
    simpa [Pi.add_def, hpAffine, MvPolynomial.eval₂_add] using (ih n).add (jh n)
  | mul_X p i ih =>
    simp only [hpAffine, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.coeff_mul]
    apply continuous_finsetSum
    intro j _
    apply Continuous.mul (ih j.1)
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C]
    split_ifs <;> fun_prop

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

private abbrev hpI := Set.Icc (0 : ℝ) 1

theorem hp_tube_transfer {ι : Type} (p : MvPolynomial ι ℝ) (e f x : ι → ℝ)
    (hh : IsHyperbolic p e) (d : ℕ)
    (htop : ∀ a b : ι → ℂ, (hpAffine p a b).natDegree ≤ d ∧
      (hpAffine p a b).coeff d = MvPolynomial.eval₂ Complex.ofRealHom a p)
    (hseg : ∀ u : hpI, MvPolynomial.eval
      (fun i => (1/2 : ℝ) * e i + u.1 * (f i - e i)) p ≠ 0)
    (hfamily : ∀ (q : hpI → Polynomial ℂ),
      (∀ u, (q u).natDegree ≤ d) → (∀ u, (q u).coeff d ≠ 0) →
      (∀ i, Continuous fun u => (q u).coeff i) →
      (∀ u z, (q u).eval z = 0 → z.im ≠ 0) →
      (∀ z, (q ⟨0, by constructor <;> norm_num⟩).eval z = 0 → z.im < 0) →
      ∀ u z, (q u).eval z = 0 → z.im < 0) :
    MvPolynomial.eval₂ Complex.ofRealHom (fun i => (x i : ℂ) + Complex.I * (f i : ℂ)) p ≠ 0 := by
  let a (u : hpI) (i : ι) : ℝ := (1/2 : ℝ) * e i + u.val * (f i - e i)
  let b (i : ι) : ℂ := (x i : ℂ) + Complex.I * ((1/2 : ℝ) * e i : ℝ)
  let q (u : hpI) := hpAffine p (fun i => (a u i : ℂ)) b
  have hn (u : hpI) : (q u).coeff d ≠ 0 := by
    change (hpAffine p _ b).coeff d ≠ 0
    rw [(htop _ b).2, hp_eval_real]
    exact_mod_cast hseg u
  have hc (j : ℕ) : Continuous fun u => (q u).coeff j := by
    apply hp_cont_coeff
    · intro i
      dsimp [a]
      fun_prop
    · exact fun _ => continuous_const
  have hreal (u : hpI) (z : ℂ) (hz : (q u).eval z = 0) (hi : z.im = 0) : False := by
    let v (i : ι) := -(a u i * z.re + x i)
    let w : ℂ := ((1/2 : ℝ) : ℂ) * Complex.I
    have he : Polynomial.aeval w (linePolynomial p e v) = (q u).eval z := by
      rw [hp_line_eval, show (q u).eval z = _ from hpAffine_eval p _ _ z]
      apply congrArg (fun y => MvPolynomial.eval₂ Complex.ofRealHom y p)
      funext i
      apply Complex.ext <;> simp [v, w, b, Complex.mul_re, Complex.mul_im, hi] <;> ring
    have := hh.2.2 v w (he.trans hz)
    norm_num [w, Complex.mul_im] at this
  let u₀ : hpI := ⟨0, by constructor <;> norm_num⟩
  have hstart (z : ℂ) (hz : (q u₀).eval z = 0) : z.im < 0 := by
    let w : ℂ := ((1/2 : ℝ) : ℂ) * (z + Complex.I)
    have he : Polynomial.aeval w (linePolynomial p e (fun i => -x i)) = (q u₀).eval z := by
      rw [hp_line_eval, show (q u₀).eval z = _ from hpAffine_eval p _ _ z]
      apply congrArg (fun y => MvPolynomial.eval₂ Complex.ofRealHom y p)
      funext i
      simp [w, a, b, u₀] <;> ring
    have hi := hh.2.2 _ w (he.trans hz)
    norm_num [w, Complex.mul_im] at hi
    linarith
  let u₁ : hpI := ⟨1, by constructor <;> norm_num⟩
  intro h
  have he : (q u₁).eval Complex.I = 0 := by
    rw [show (q u₁).eval Complex.I = _ from hpAffine_eval p _ _ _]
    convert h using 2
    funext i
    simp [a, b, u₁] <;> ring
  have := hfamily q (fun u => (htop _ _).1) hn hc hreal hstart u₁ _ he
  norm_num at this

theorem hp_segment_near {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ) (e : ι → ℝ)
    (hh : IsHyperbolic p e) :
    ∃ r : ℝ, 0 < r ∧ ∀ f : ι → ℝ, ‖f - e‖ < r → ∀ u : hpI,
      MvPolynomial.eval (fun i => (1/2 : ℝ) * e i + u.val * (f i - e i)) p ≠ 0 := by
  classical
  obtain ⟨d,hd⟩ := hh.1
  let c : ι → ℝ := (1/2 : ℝ) • e
  have hc : MvPolynomial.eval c p ≠ 0 := by
    rw [show c = (1/2 : ℝ) • e from rfl, hd.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hh.2.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_ne_fun (MvPolynomial.continuous_eval p) continuous_const) c hc
  refine ⟨r, hr, fun f hf u => ?_⟩
  apply hball
  change dist (c + u.val • (f - e)) c < r
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg u.property.1]
  exact lt_of_le_of_lt (by simpa using
    mul_le_mul_of_nonneg_right u.property.2 (norm_nonneg (f - e))) hf
```

```lean
namespace MarkedReality

noncomputable def form {ι : Type} (a b : MvPolynomial ι ℝ) :
    MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some b + MvPolynomial.X none * MvPolynomial.rename some a

private theorem root_norm_bound (P : Polynomial ℂ) (u v : ℂ) (hu : u.im ≠ 0)
    (hP : ∀ w : ℂ, P.eval w = 0 → w.im = 0) :
    ‖P.eval v‖ ≤ (1 + ‖v-u‖ / |u.im|) ^ P.natDegree * ‖P.eval u‖ := by
  classical
  let K := 1 + ‖v-u‖ / |u.im|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have aux (n : ℕ) : ∀ Q : Polynomial ℂ, Q.natDegree = n →
      (∀ w : ℂ, Q.eval w = 0 → w.im = 0) →
      ‖Q.eval v‖ ≤ K ^ n * ‖Q.eval u‖ := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro Q hdeg hreal
      by_cases hzero : n = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero (hdeg.trans hzero), hzero]
        simp
      · have hd : Q.natDegree ≠ 0 := by rwa [hdeg]
        have hpos : 0 < Q.natDegree := Nat.pos_of_ne_zero hd
        have hQ : Q ≠ 0 := fun h => hd (by simp [h])
        obtain ⟨w, hw⟩ : ∃ w : ℂ, Q.IsRoot w := by
          first
          | exact IsAlgClosed.exists_root Q hd
          | apply IsAlgClosed.exists_root
            intro he
            exact hd (Polynomial.natDegree_eq_zero_of_degree_le_zero he.le)
          | apply Complex.exists_root
            first
            | exact hd
            | exact hpos
            | rw [Polynomial.degree_eq_natDegree hQ]
              exact_mod_cast hpos
          | have sp := IsAlgClosed.splits Q
            have hh : Q.roots.card = Q.natDegree := by
              first
              | exact sp.natDegree_eq_card_roots.symm
              | exact sp.card_roots
              | exact?
            have hm : 0 < Q.roots.card := hh.symm ▸ hpos
            obtain ⟨w, hw⟩ := Multiset.card_pos_iff_exists_mem.mp hm
            exact ⟨w, (Polynomial.mem_roots hQ).mp hw⟩
        obtain ⟨S, hS⟩ := Polynomial.dvd_iff_isRoot.mpr hw
        have hS0 : S ≠ 0 := fun hz => hQ (by simpa [hz] using hS)
        have hn : n = 1 + S.natDegree := by
          rw [← hdeg, hS, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero w) hS0]
          simp
        have hs := ih S.natDegree (by omega) S rfl
          (fun z hz => hreal z (by simp [hS, hz]))
        have hre : (w.re : ℂ) = w := by
          have hi := hreal w hw
          apply Complex.ext <;> simp [hi]
        have hi : |u.im| ≤ ‖u-w‖ := by
          simpa only [← hre, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.ofReal_re]
            using Complex.abs_im_le_norm (u - (w.re : ℂ))
        have hm := mul_le_mul_of_nonneg_left hi
          (div_nonneg (norm_nonneg (v-u)) (abs_nonneg u.im))
        rw [div_mul_cancel₀ _ (abs_ne_zero.mpr hu)] at hm
        have hdist : ‖v-w‖ ≤ K * ‖u-w‖ := calc
          ‖v-w‖ = ‖(v-u)+(u-w)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖v-u‖ + ‖u-w‖ := norm_add_le _ _
          _ ≤ _ := by dsimp [K]; rw [add_mul, one_mul]; linarith only [hm]
        simp only [hS, hn, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, norm_mul, pow_add, pow_one]
        calc
          _ ≤ (K * ‖u-w‖) * (K ^ S.natDegree * ‖S.eval u‖) :=
            mul_le_mul hdist hs (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))
          _ = _ := by ring
  exact aux P.natDegree P rfl hP

private theorem slope_ne (A B : Polynomial ℂ)
    (ha : ∃ v : ℂ, A.eval v ≠ 0)
    (hr : ∀ (s : ℝ) (w : ℂ), B.eval w + (s : ℂ) * A.eval w = 0 → w.im = 0)
    (u : ℂ) (hu : u.im ≠ 0) : A.eval u ≠ 0 := by
  intro hz
  obtain ⟨v, hv⟩ := ha
  let K := 1 + ‖v-u‖ / |u.im|
  let N := max B.natDegree A.natDegree
  let T := K ^ N * ‖B.eval u‖
  have hk : 1 ≤ K := by
    dsimp [K]
    linarith only [div_nonneg (norm_nonneg (v-u)) (abs_nonneg u.im)]
  have hT : 0 ≤ T := mul_nonneg (pow_nonneg (zero_le_one.trans hk) _) (norm_nonneg _)
  have bound (s : ℝ) : ‖B.eval v + (s : ℂ) * A.eval v‖ ≤ T := by
    let Q := B + Polynomial.C (s : ℂ) * A
    have hd : Q.natDegree ≤ N := by
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le_max le_rfl
      simpa using Polynomial.natDegree_mul_le (Polynomial.C (s : ℂ)) A
    have hb := root_norm_bound Q u v hu (fun w h => hr s w (by simpa [Q] using h))
    have hpow : K ^ Q.natDegree ≤ K ^ N := pow_le_pow_right₀ hk hd
    exact (show ‖B.eval v + (s : ℂ) * A.eval v‖ ≤ K ^ Q.natDegree * ‖B.eval u‖ by
      simpa only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hz,
        mul_zero, add_zero, K] using hb).trans
      (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
  let s := (T + ‖B.eval v‖ + 1) / ‖A.eval v‖
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have he : s * ‖A.eval v‖ = T + ‖B.eval v‖ + 1 :=
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)
  have hl : s * ‖A.eval v‖ ≤ T + ‖B.eval v‖ := calc
    s * ‖A.eval v‖ = ‖(s : ℂ) * A.eval v‖ := by simp [abs_of_nonneg hs]
    _ = ‖(B.eval v + (s : ℂ) * A.eval v) - B.eval v‖ := by rw [add_sub_cancel_left]
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add (bound s) le_rfl
  linarith only [he, hl]

private noncomputable def V {ι : Type} (e y : ι → ℝ) (w : ℂ) :
    MvPolynomial ι ℝ →+* ℂ :=
  MvPolynomial.eval₂Hom Complex.ofRealHom (fun i => (e i : ℂ) * w - (y i : ℂ))

private theorem lineV {ι : Type} (p : MvPolynomial ι ℝ) (e y : ι → ℝ) (w : ℂ) :
    Polynomial.aeval w (linePolynomial p e y) = V e y w p := by
  let F : MvPolynomial ι ℝ →+* ℂ :=
    (Polynomial.aeval w : Polynomial ℝ →ₐ[ℝ] ℂ).toRingHom.comp
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (y i)))
  change F p = V e y w p
  have hX (i : ι) : F (MvPolynomial.X i) = V e y w (MvPolynomial.X i) := by simp [F, V]
  induction p using MvPolynomial.induction_on
  · simp [F, V]
  · rename_i p q hp hq
    simp only [map_add, hp, hq]
  · rename_i p i hp
    simp only [map_mul, hp, hX]

private theorem formV {ι : Type} (a b : MvPolynomial ι ℝ)
    (e : ι → ℝ) (x : Option ι → ℝ) (w : ℂ) :
    Polynomial.aeval w (linePolynomial (form a b) (pairSection e) x) =
      V e (x ∘ some) w b - (x none : ℂ) * V e (x ∘ some) w a := by
  rw [lineV]
  let F := V (pairSection e) x w
  have ren (p : MvPolynomial ι ℝ) : F (MvPolynomial.rename some p) = V e (x ∘ some) w p := by
    change MvPolynomial.eval₂ Complex.ofRealHom _ (MvPolynomial.rename some p) = _
    simp only [MvPolynomial.eval₂_rename] <;> rfl
  have hX : F (MvPolynomial.X none) = -(x none : ℂ) := by simp [F, V, pairSection]
  change F (_ + _ * _) = _
  rw [map_add, map_mul, ren, ren, hX]
  ring

private theorem continuousV {ι : Type} (e y : ι → ℝ) (w : ℂ) (p : MvPolynomial ι ℝ) :
    Continuous (fun r : ℝ => V e (r • y) w p) := by
  induction p using MvPolynomial.induction_on
  · simp [V] <;> fun_prop
  · rename_i p q hp hq
    simp only [map_add]
    exact hp.add hq
  · rename_i p i hp
    simp only [map_mul]
    apply hp.mul
    simp [V, smul_eq_mul] <;> fun_prop

private theorem ratio_ne {ι : Type} (a b : MvPolynomial ι ℝ) (e y : ι → ℝ)
    (hp : IsHyperbolic (form a b) (pairSection e))
    (ha : ∃ w : ℂ, Polynomial.aeval w (linePolynomial a e y) ≠ 0)
    (u : ℂ) (hu : u.im ≠ 0) :
    V e y u a ≠ 0 ∧ (V e y u b / V e y u a).im ≠ 0 := by
  let P (p : MvPolynomial ι ℝ) := (linePolynomial p e y).map (algebraMap ℝ ℂ)
  have ev (p : MvPolynomial ι ℝ) (w : ℂ) : (P p).eval w = V e y w p := by
    simp only [P, ← lineV, Polynomial.eval_map, Polynomial.aeval_def]
  have realShift (s : ℝ) (w : ℂ)
      (h : V e y w b + (s : ℂ) * V e y w a = 0) : w.im = 0 := by
    let x : Option ι → ℝ := fun | none => -s | some i => y i
    apply hp.2.2 x w
    rw [formV]
    change V e y w b - ((-s : ℝ) : ℂ) * V e y w a = 0
    simpa using h
  have hA : V e y u a ≠ 0 := by
    rw [← ev]
    apply slope_ne (P a) (P b) _ _ u hu
    · obtain ⟨v, hv⟩ := ha
      exact ⟨v, by rwa [ev, ← lineV]⟩
    · intro s w h
      exact realShift s w (by simpa only [ev] using h)
  refine ⟨hA, ?_⟩
  let r := V e y u b / V e y u a
  intro hr
  have hre : (r.re : ℂ) = r := by
    change r.im = 0 at hr
    apply Complex.ext <;> simp [hr]
  have he : r * V e y u a = V e y u b := div_mul_cancel₀ _ hA
  apply hu (realShift (-r.re) u ?_)
  rw [Complex.ofReal_neg, hre, neg_mul, he]
  ring

theorem glued_roots_real {ι : Type} (a b c d : MvPolynomial ι ℝ) (e : ι → ℝ)
    (hp : IsHyperbolic (form a b) (pairSection e))
    (hq : IsHyperbolic (form c d) (pairSection e))
    (ha : ∀ y : ι → ℝ, ∃ w : ℂ, Polynomial.aeval w (linePolynomial a e y) ≠ 0)
    (hc : ∀ y : ι → ℝ, ∃ w : ℂ, Polynomial.aeval w (linePolynomial c e y) ≠ 0)
    (k l : ℝ) (horient : 0 < k*l)
    (hb : linePolynomial b e 0 = Polynomial.C k * Polynomial.X * linePolynomial a e 0)
    (hd : linePolynomial d e 0 = Polynomial.C l * Polynomial.X * linePolynomial c e 0)
    (x : Option ι → ℝ) (t : ℂ)
    (ht : Polynomial.aeval t
      (linePolynomial (form (a*c) (b*c+a*d)) (pairSection e) x) = 0) : t.im = 0 := by
  by_contra hn
  let y := x ∘ some
  have F (v : ι → ℝ) := ratio_ne a b e v hp (ha v) t hn
  have G (v : ι → ℝ) := ratio_ne c d e v hq (hc v) t hn
  let H (s : ℝ) :=
    (V e (s • y) t b / V e (s • y) t a).im * (V e (s • y) t d / V e (s • y) t c).im
  have hH : Continuous H :=
    (Complex.continuous_im.comp ((continuousV e y t b).div (continuousV e y t a)
      (fun s => (F (s • y)).1))).mul
    (Complex.continuous_im.comp ((continuousV e y t d).div (continuousV e y t c)
      (fun s => (G (s • y)).1)))
  have hne (s : ℝ) : H s ≠ 0 := mul_ne_zero (F (s • y)).2 (G (s • y)).2
  have ratio0 (p q : MvPolynomial ι ℝ) (r : ℝ)
      (h : linePolynomial q e 0 = Polynomial.C r * Polynomial.X * linePolynomial p e 0)
      (h0 : V e 0 t p ≠ 0) : V e 0 t q / V e 0 t p = (r : ℂ)*t := by
    apply (div_eq_iff h0).2
    simpa [lineV] using congrArg (Polynomial.aeval t : Polynomial ℝ → ℂ) h
  have hzero : 0 < H 0 := by
    simp only [H, zero_smul, ratio0 a b k hb (F 0).1, ratio0 c d l hd (G 0).1,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    nlinarith only [mul_pos horient (sq_pos_of_ne_zero hn)]
  have hone : 0 < H 1 := by
    by_contra! h
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
      hH.neg.continuousOn (show (0 : ℝ) ∈ Set.Icc (-(H 0)) (-(H 1)) from
        ⟨by linarith, by linarith⟩)
    change -(H s) = 0 at hs
    exact hne s (neg_eq_zero.mp hs)
  have hpos : 0 < (V e y t b / V e y t a).im * (V e y t d / V e y t c).im := by
    simpa only [H, one_smul] using hone
  rw [formV, map_add, map_mul, map_mul, map_mul] at ht
  change V e y t b * V e y t c + V e y t a * V e y t d -
    (x none : ℂ) * (V e y t a * V e y t c) = 0 at ht
  have he : V e y t b / V e y t a + V e y t d / V e y t c = (x none : ℂ) := by
    field_simp [(F y).1, (G y).1]
    linear_combination ht
  have him := congrArg Complex.im he
  simp only [Complex.add_im, Complex.ofReal_im] at him
  have he' : (V e y t d / V e y t c).im = -(V e y t b / V e y t a).im := by
    linarith only [him]
  rw [he', mul_neg] at hpos
  exact (not_lt_of_ge (neg_nonpos.mpr (mul_self_nonneg _))) hpos

end MarkedReality
```

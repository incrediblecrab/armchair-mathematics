```lean
open scoped BigOperators

private theorem marked_real_factorization (n : ℕ) :
    ∀ p : Polynomial ℂ, p.natDegree = n →
      (∀ t : ℂ, p.eval t = 0 → t.im = 0) →
      ∃ k : ℂ, ∃ r : Fin n → ℝ, ∀ t : ℂ,
        p.eval t = k * ∏ i, (t - (r i : ℂ)) := by
  induction n with
  | zero =>
    intro p hd _
    refine ⟨p.coeff 0, fun _ => 0, fun t => ?_⟩
    calc
      p.eval t = (Polynomial.C (p.coeff 0)).eval t :=
        congrArg (fun q : Polynomial ℂ => q.eval t)
          (Polynomial.eq_C_of_natDegree_eq_zero hd)
      _ = _ := by simp
  | succ n ih =>
    intro p hd hr
    have hn : p.natDegree ≠ 0 := by omega
    have hp : p ≠ 0 := by rintro rfl; simp at hn
    obtain ⟨w, hw⟩ : ∃ w : ℂ, p.IsRoot w := by
      first
      | exact IsAlgClosed.exists_root p hn
      | exact IsAlgClosed.exists_root ℂ p hn
      | apply IsAlgClosed.exists_root
        first
        | exact Nat.pos_of_ne_zero hn
        | simpa [Polynomial.degree_eq_natDegree hp, hd]
        | omega
      | have hc : p.roots.card = p.natDegree := by
          first
          | exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
          | exact (IsAlgClosed.splits p).card_roots
          | exact (IsAlgClosed.splits p).card_roots_eq_natDegree
          | exact?
        obtain ⟨w, hw⟩ := Multiset.card_pos_iff_exists_mem.mp
          (show 0 < p.roots.card by omega)
        exact ⟨w, (Polynomial.mem_roots hp).mp hw⟩
    have hwR : (w.re : ℂ) = w := by
      apply Complex.ext <;> simp [hr w hw]
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hw
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hp (by simpa using hq)
    have hdq : q.natDegree = n := by
      rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hq0,
        Polynomial.natDegree_X_sub_C] at hd
      omega
    obtain ⟨k, r, hk⟩ := ih q hdq (fun t ht => hr t (by simp [hq, ht]))
    refine ⟨k, Fin.cons w.re r, fun t => ?_⟩
    rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, hk, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hwR]
    ring

private noncomputable def markedScale (p : Polynomial ℝ) (u : ℂ) (s : ℝ) : ℂ :=
  ∑ i ∈ Finset.range (p.natDegree + 1),
    (p.coeff i : ℂ) * u ^ i * (s : ℂ) ^ (p.natDegree - i)

private theorem markedScale_zero (p : Polynomial ℝ) (u : ℂ) :
    markedScale p u 0 = (p.leadingCoeff : ℂ) * u ^ p.natDegree := by
  unfold markedScale
  rw [Finset.sum_eq_single p.natDegree]
  · simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_natDegree]
  · intro j hj hjn
    have h := Finset.mem_range.mp hj
    have h' : p.natDegree - j ≠ 0 := by omega
    simp [h']
  · simp

private theorem markedScale_pos (p : Polynomial ℝ) (u : ℂ) {s : ℝ} (hs : 0 < s) :
    markedScale p u s = (s : ℂ) ^ p.natDegree * Polynomial.aeval (u / (s : ℂ)) p := by
  have he (v : ℂ) : Polynomial.aeval v p =
      ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℂ) * v ^ i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [markedScale, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  have hp : (s : ℂ) ^ p.natDegree =
      (s : ℂ) ^ i * (s : ℂ) ^ (p.natDegree - i) := by
    rw [← pow_add, show i + (p.natDegree - i) = p.natDegree by omega]
  rw [hp, div_pow]
  field_simp [hsc] <;> ring

private theorem marked_ratio_from_real_pencil (a b : Polynomial ℝ)
    (hd : b.natDegree = a.natDegree + 1)
    (hp : 0 < b.leadingCoeff / a.leadingCoeff)
    (hr : ∀ (s : ℝ) (v : ℂ),
      Polynomial.aeval v b + (s : ℂ) * Polynomial.aeval v a = 0 → v.im = 0)
    (u : ℂ) (hu : 0 < u.im) :
    Polynomial.aeval u a ≠ 0 ∧
      0 < (Polynomial.aeval u b / Polynomial.aeval u a).im := by
  classical
  let A := fun t : ℂ => Polynomial.aeval t a
  let B := fun t : ℂ => Polynomial.aeval t b
  have ha : a.leadingCoeff ≠ 0 := by
    intro h
    simp [h] at hp
  have hf (s : ℝ) : ∃ k : ℂ, ∃ r : Fin b.natDegree → ℝ, ∀ t : ℂ,
      B t + (s : ℂ) * A t = k * ∏ i, (t - (r i : ℂ)) := by
    let q := (b + Polynomial.C s * a).map (algebraMap ℝ ℂ)
    have he (t : ℂ) : q.eval t = B t + (s : ℂ) * A t := by
      change ((b + Polynomial.C s * a).map (algebraMap ℝ ℂ)).eval t = _
      rw [Polynomial.eval_map]
      change Polynomial.aeval t (b + Polynomial.C s * a) = _
      simp [A, B]
    have hc : (Polynomial.C s * a).natDegree ≤ a.natDegree := by
      have h : (Polynomial.C s * a).natDegree ≤
          (Polynomial.C s).natDegree + a.natDegree := Polynomial.natDegree_mul_le
      simpa using h
    have hq : q.natDegree = b.natDegree := by
      calc
        q.natDegree = (b + Polynomial.C s * a).natDegree := by
          dsimp only [q]
          apply Polynomial.natDegree_map_eq_of_injective
          exact (algebraMap ℝ ℂ).injective
        _ = _ := Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)
    obtain ⟨k, r, hk⟩ := marked_real_factorization b.natDegree q hq
      (fun t ht => hr s t ((he t).symm.trans ht))
    exact ⟨k, r, fun t => (he t).symm.trans (hk t)⟩
  have hav : ∃ v : ℂ, A v ≠ 0 := by
    by_contra! h
    have he : a.map (algebraMap ℝ ℂ) = 0 := by
      apply Polynomial.funext
      intro t
      simpa [A, Polynomial.aeval_def, Polynomial.eval_map] using h t
    have haz : a = 0 := by
      ext i
      have hh := congrArg (fun q : Polynomial ℂ => q.coeff i) he
      simpa [Polynomial.coeff_map] using hh
    exact ha (by simp [haz])
  have hA (v : ℂ) (hv : 0 < v.im) : A v ≠ 0 :=
    glue_marked_slope_nonzero A B hf hav hv
  have hIm (v : ℂ) (hv : 0 < v.im) : (B v / A v).im ≠ 0 := by
    intro hz
    have he : ((B v / A v).re : ℂ) = B v / A v := by
      apply Complex.ext <;> simp [hz]
    apply hv.ne'
    apply hr (-(B v / A v).re) v
    change B v + ((-(B v / A v).re : ℝ) : ℂ) * A v = 0
    rw [Complex.ofReal_neg, he, neg_mul, div_mul_cancel₀ _ (hA v hv), add_neg_cancel]
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have haC : (a.leadingCoeff : ℂ) ≠ 0 := by exact_mod_cast ha
  have hdiv (s : ℝ) (hs : 0 < s) : 0 < (u / (s : ℂ)).im := by
    simpa only [Complex.div_ofReal_im] using div_pos hu hs
  let F : ℝ → ℝ := fun s => (markedScale b u s / markedScale a u s).im
  have hF0 : 0 < F 0 := by
    have he : markedScale b u 0 / markedScale a u 0 =
        ((b.leadingCoeff / a.leadingCoeff : ℝ) : ℂ) * u := by
      rw [markedScale_zero, markedScale_zero, hd, pow_succ]
      push_cast
      field_simp [haC, hu0] <;> ring
    change 0 < (markedScale b u 0 / markedScale a u 0).im
    rw [he]
    simpa [Complex.mul_im] using mul_pos hp hu
  have hFs (s : ℝ) (hs : 0 < s) :
      F s = s * (B (u / (s : ℂ)) / A (u / (s : ℂ))).im := by
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hAv := hA _ (hdiv s hs)
    have he : markedScale b u s / markedScale a u s =
        (s : ℂ) * (B (u / (s : ℂ)) / A (u / (s : ℂ))) := by
      rw [markedScale_pos b u hs, markedScale_pos a u hs, hd, pow_succ]
      change ((s : ℂ) ^ a.natDegree * s * B _) / ((s : ℂ) ^ a.natDegree * A _) = _
      field_simp [hsC, hAv] <;> ring
    change (markedScale b u s / markedScale a u s).im = _
    rw [he]
    simp [Complex.mul_im]
  have hscale (p : Polynomial ℝ) : Continuous (markedScale p u) := by
    unfold markedScale
    fun_prop
  have hcont : ContinuousOn F (Set.Icc 0 1) := by
    apply Complex.continuous_im.comp_continuousOn
    apply (hscale b).continuousOn.div (hscale a).continuousOn
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · subst s
      rw [markedScale_zero]
      exact mul_ne_zero haC (pow_ne_zero _ hu0)
    · rw [markedScale_pos a u h]
      exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h.ne')) (hA _ (hdiv s h))
  have hF1 : 0 < F 1 := by
    by_contra! hle
    obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hcont
      (show (0 : ℝ) ∈ Set.Icc (F 1) (F 0) from ⟨hle, hF0.le⟩)
    rcases hs.1.eq_or_lt with h | h
    · subst s
      exact hF0.ne' hzero
    · rw [hFs s h] at hzero
      exact (mul_ne_zero h.ne' (hIm _ (hdiv s h))) hzero
  rw [hFs 1 zero_lt_one] at hF1
  exact ⟨hA u hu, by simpa [A, B] using hF1⟩

theorem markedGlue_upper_from_real_pencils (a b c d : Polynomial ℝ)
    (hab : b.natDegree = a.natDegree + 1) (hcd : d.natDegree = c.natDegree + 1)
    (hp : 0 < b.leadingCoeff / a.leadingCoeff) (hq : 0 < d.leadingCoeff / c.leadingCoeff)
    (hF : ∀ (s : ℝ) (v : ℂ), Polynomial.aeval v (b + Polynomial.C s * a) = 0 → v.im = 0)
    (hG : ∀ (s : ℝ) (v : ℂ), Polynomial.aeval v (d + Polynomial.C s * c) = 0 → v.im = 0)
    (z u : ℂ) (hz : 0 ≤ z.im) (hu : 0 < u.im) :
    z * Polynomial.aeval u a * Polynomial.aeval u c +
      Polynomial.aeval u b * Polynomial.aeval u c +
      Polynomial.aeval u a * Polynomial.aeval u d ≠ 0 := by
  obtain ⟨hA, hBA⟩ := marked_ratio_from_real_pencil a b hab hp
    (fun s v h => hF s v (by simpa using h)) u hu
  obtain ⟨hC, hDC⟩ := marked_ratio_from_real_pencil c d hcd hq
    (fun s v h => hG s v (by simpa using h)) u hu
  have hn : z + Polynomial.aeval u b / Polynomial.aeval u a +
      Polynomial.aeval u d / Polynomial.aeval u c ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.add_im, Complex.zero_im] at hi
    linarith
  intro h
  apply hn
  field_simp [hA, hC]
  linear_combination h

private theorem marked_real_roots_of_upper (p : Polynomial ℝ)
    (hn : ∀ u : ℂ, 0 < u.im → Polynomial.aeval u p ≠ 0) :
    ∀ u : ℂ, Polynomial.aeval u p = 0 → u.im = 0 := by
  intro u hu
  rcases lt_trichotomy 0 u.im with h | h | h
  · exact (hn u h hu).elim
  · exact h.symm
  · have he (q : Polynomial ℝ) : Polynomial.aeval ((starRingEnd ℂ) u) q =
        (starRingEnd ℂ) (Polynomial.aeval u q) := by
      induction q using Polynomial.induction_on' with
      | add f g hf hg => simp only [map_add, hf, hg]
      | monomial n r =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp
    have hpos : 0 < ((starRingEnd ℂ) u).im := by
      change 0 < -u.im
      exact neg_pos.mpr h
    exact (hn _ hpos (by rw [he, hu, map_zero])).elim

theorem markedGlue_real_roots_from_real_pencils (a b c d : Polynomial ℝ)
    (hab : b.natDegree = a.natDegree + 1) (hcd : d.natDegree = c.natDegree + 1)
    (hp : 0 < b.leadingCoeff / a.leadingCoeff) (hq : 0 < d.leadingCoeff / c.leadingCoeff)
    (hF : ∀ (s : ℝ) (v : ℂ), Polynomial.aeval v (b + Polynomial.C s * a) = 0 → v.im = 0)
    (hG : ∀ (s : ℝ) (v : ℂ), Polynomial.aeval v (d + Polynomial.C s * c) = 0 → v.im = 0)
    (z k : ℝ) (hk : 0 ≤ k) :
    ∀ u : ℂ, Polynomial.aeval u
      ((Polynomial.C z + Polynomial.C k * Polynomial.X) * a * c + b * c + a * d) = 0 →
      u.im = 0 := by
  apply marked_real_roots_of_upper
  intro u hu
  have hz : 0 ≤ ((z : ℂ) + (k : ℂ) * u).im := by
    simpa [Complex.mul_im] using mul_nonneg hk hu.le
  simpa using markedGlue_upper_from_real_pencils a b c d hab hcd hp hq hF hG
    ((z : ℂ) + (k : ℂ) * u) u hz hu
```

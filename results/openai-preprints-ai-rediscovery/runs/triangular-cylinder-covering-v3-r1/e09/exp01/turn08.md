```lean
theorem triSep_positive_orthant_dual {n : ℕ} {S : Set (Fin n → ℝ)}
    (hne : S.Nonempty) (hS : Convex ℝ S)
    (hmiss : ∀ v ∈ S, ¬ ∀ i, 0 < v i) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ v ∈ S, ∑ i, w i * v i ≤ 0 := by
  classical
  let O : Set (Fin n → ℝ) := {v | ∀ i, 0 < v i}
  have hopen : IsOpen O := by
    have he : O = ⋂ i : Fin n, {v : Fin n → ℝ | 0 < v i} := by
      ext v
      simp [O]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hconv : Convex ℝ O := by
    intro x hx y hy a b ha hb hab i
    change 0 < a * x i + b * y i
    have hxi := hx i
    have hyi := hy i
    rcases eq_or_lt_of_le ha with he | hp
    · have h1 : b = 1 := by linarith
      simpa [← he, h1] using hyi
    · exact add_pos_of_pos_of_nonneg (mul_pos hp hxi) (mul_nonneg hb hyi.le)
  have hdis : Disjoint O S :=
    Set.disjoint_left.mpr fun _ hv hs => hmiss _ hs hv
  obtain ⟨f, u, ho, hs⟩ := geometric_hahn_banach_open hconv hopen hS hdis
  let one : Fin n → ℝ := fun _ => 1
  let e (i : Fin n) : Fin n → ℝ := Pi.single i 1
  have he (i j : Fin n) : 0 ≤ e i j := by
    by_cases h : j = i <;> simp [e, Pi.single_apply, h]
  have h1 : one ∈ O := fun _ => zero_lt_one
  have hu₁ := ho one h1
  have hcoef (i : Fin n) : f (e i) ≤ 0 := by
    by_contra! h
    let t := (u - f one) / f (e i)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu₁.le) h.le
    have hm : t * f (e i) = u - f one := div_mul_cancel₀ _ h.ne'
    have hpos : one + t • e i ∈ O := by
      intro j
      change 0 < (1 : ℝ) + t * e i j
      linarith only [mul_nonneg ht (he i j)]
    have H := ho _ hpos
    rw [map_add, map_smul] at H
    change f one + t * f (e i) < u at H
    linarith
  have hu : 0 ≤ u := by
    by_contra! hu
    have hn : f one < 0 := hu₁.trans hu
    let t := u / f one
    have ht : 0 < t := div_pos_of_neg_of_neg hu hn
    have hp : t • one ∈ O := by
      intro i
      change 0 < t * 1
      simpa using ht
    have H := ho _ hp
    rw [map_smul] at H
    change t * f one < u at H
    exact H.ne (div_mul_cancel₀ _ hn.ne)
  let a (i : Fin n) := -f (e i)
  have ha (i : Fin n) : 0 ≤ a i := neg_nonneg.mpr (hcoef i)
  have hrepr (v : Fin n → ℝ) : ∑ i, a i * v i = -f v := by
    have hev (i : Fin n) : v i • e i = Pi.single i (v i) := by
      ext j
      by_cases h : j = i <;> simp [e, Pi.single_apply, h, Pi.smul_apply]
    have hei : ∑ i, v i • e i = v := by
      simp only [hev, Finset.univ_sum_single]
    calc
      _ = -∑ i, v i * f (e i) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [a]
        ring
      _ = -f v := by
        conv_rhs => rw [← hei, map_sum]
        simp only [map_smul, smul_eq_mul]
  have hsome : ∃ i, 0 < a i := by
    by_contra! hn
    have hz (v : Fin n → ℝ) : f v = 0 := by
      have hh := hrepr v
      simp [fun i => le_antisymm (hn i) (ha i)] at hh
      exact hh
    obtain ⟨x, hx⟩ := hne
    have hh := hs x hx
    rw [hz] at hh
    rw [hz] at hu₁
    linarith
  obtain ⟨i, hi⟩ := hsome
  let D := ∑ k, a k
  have hD : 0 < D := Finset.sum_pos' (fun k _ => ha k) ⟨i, Finset.mem_univ _, hi⟩
  refine ⟨fun k => a k / D, fun k => div_nonneg (ha k) hD.le, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hD.ne'
  · intro v hv
    have heq (k : Fin n) : a k / D * v k = (a k * v k) / D := by ring
    simp only [heq, ← Finset.sum_div, hrepr]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hu.trans (hs v hv))) hD.le
```

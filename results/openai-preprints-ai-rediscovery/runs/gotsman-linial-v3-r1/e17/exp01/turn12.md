```lean
theorem pxWrongMass {X : Type*} (S : Finset X) (w u : X → ℝ) (t : ℝ)
    (ht : t = 1 ∨ t = -1) (hu : ∀ x ∈ S, u x = 1 ∨ u x = -1)
    (hw : ∑ x ∈ S, w x = 1) (hm : ∑ x ∈ S, w x * u x = t) :
    (∑ x ∈ S.filter (fun x => u x ≠ t), w x) = 0 := by
  classical
  have h : 2 * (∑ x ∈ S.filter (fun x => u x ≠ t), w x) =
      (∑ x ∈ S, w x) - t * ∑ x ∈ S, w x * u x := by
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases ht with rfl | rfl <;> rcases hu x hx with hp | hp <;>
      norm_num [hp] <;> ring
  rw [hw, hm] at h
  rcases ht with rfl | rfl <;> linarith only [h]

theorem pxWrongCard {X : Type*} (S T : Finset X) (w : X → ℝ)
    (hsub : T ⊆ S) (hnz : ∀ x ∈ S, w x ≠ 0)
    (hs : ∑ x ∈ S, w x = 1) (ht : ∑ x ∈ T, w x = 0) :
    T.card < S.card ∧ T.card ≠ 1 := by
  classical
  constructor
  · by_contra! hc
    have he := Finset.eq_of_subset_of_card_le hsub hc
    rw [he, hs] at ht
    norm_num at ht
  · intro hc
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
    have hmem : x ∈ T := by simp [hx]
    exact hnz x (hsub hmem) (by simpa [hx] using ht)

theorem pxWrongBudget {Y : Type*} [Fintype Y] (s R : Y → ℕ)
    (hlt : ∀ y, R y < s y) (hne : ∀ y, R y ≠ 1)
    (hbal : ∑ y, ((s y : ℝ)-2) = 0) :
    (∑ y, (R y : ℝ)) ≤ 2 * ∑ y, if s y = 1 then (1 : ℝ) else 0 := by
  classical
  calc
    _ ≤ ∑ y, (2 * (if s y = 1 then (1 : ℝ) else 0) + 2*((s y : ℝ)-2)) := by
      apply Finset.sum_le_sum
      intro y _
      have hr := hlt y
      have hn := hne y
      by_cases h₁ : s y = 1
      · have hz : R y = 0 := by omega
        norm_num [h₁, hz]
      by_cases h₂ : s y = 2
      · have hz : R y = 0 := by omega
        norm_num [h₂, hz]
      · have h₃ : 3 ≤ s y := by omega
        have h₃' : (3 : ℝ) ≤ (s y : ℝ) := by exact_mod_cast h₃
        have hr' : (R y : ℝ) + 1 ≤ (s y : ℝ) := by
          exact_mod_cast (show R y + 1 ≤ s y by omega)
        rw [if_neg h₁]
        linarith only [h₃', hr']
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hbal, mul_zero, add_zero]

theorem pxCylinderFloor (m l h : ℕ) (hl : l ≤ m) (H : ℝ)
    (hf : (2 : ℝ)^(m-l+h) ≤ (2 : ℝ)^(h+1)*H) :
    (2 : ℝ)^m ≤ (2 : ℝ)^(l+1)*H := by
  rw [pow_add, pow_succ] at hf
  have hc : (2 : ℝ)^(m-l) ≤ 2*H := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < (2 : ℝ)^h by positivity)).mp
    linarith only [hf]
  calc
    (2 : ℝ)^m = (2 : ℝ)^(m-l)*(2 : ℝ)^l := by
      rw [← pow_add, Nat.sub_add_cancel hl]
    _ ≤ (2*H)*(2 : ℝ)^l := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem pxPinRigidity {Y : Type*} [Fintype Y] (s R : Y → ℕ) (L : ℕ)
    (hlt : ∀ y, R y < s y) (hne : ∀ y, R y ≠ 1)
    (hbal : ∑ y, ((s y : ℝ)-2) = 0)
    (hfloor : (∃ y, R y ≠ 0) →
      (Fintype.card Y : ℝ) ≤ (2 : ℝ)^(L+1)*∑ y, (R y : ℝ))
    (hsmall : (2 : ℝ)^(L+2)*(∑ y, if s y = 1 then (1 : ℝ) else 0) <
      (Fintype.card Y : ℝ)) :
    ∀ y, R y = 0 := by
  intro y
  by_contra hy
  have hf := hfloor ⟨y,hy⟩
  have hc := mul_le_mul_of_nonneg_left (pxWrongBudget s R hlt hne hbal)
    (show 0 ≤ (2 : ℝ)^(L+1) by positivity)
  have he : (2 : ℝ)^(L+2) = (2 : ℝ)^(L+1)*2 := pow_succ _ _
  rw [he] at hsmall
  linarith only [hf, hc, hsmall]

theorem pxPinnedSingleton {d : ℕ} (S : Finset (Cube d)) (A : Fin d → ℝ)
    (h : ∀ x ∈ S, ∀ j, cubeCoord x j = A j) : S.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  funext j
  have he := (h x hx j).trans (h y hy j).symm
  cases h₁ : x j <;> cases h₂ : y j <;>
    first | rfl | norm_num [cubeCoord, h₁, h₂] at he

theorem pxMeanTwoRigid {Y : Type*} [Fintype Y] (s : Y → ℕ)
    (hmax : ∀ y, s y ≤ 2) (hbal : ∑ y, ((s y : ℝ)-2) = 0) :
    ∀ y, s y = 2 := by
  intro y
  have hnn (z : Y) : 0 ≤ (2 : ℝ) - (s z : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast hmax z)
  have hz : (∑ z, ((2 : ℝ)-(s z : ℝ))) = 0 := by
    calc
      _ = ∑ z, -((s z : ℝ)-2) :=
        Finset.sum_congr rfl fun z _ => (neg_sub (s z : ℝ) 2).symm
      _ = 0 := by rw [Finset.sum_neg_distrib, hbal, neg_zero]
  have hh := Finset.single_le_sum (s := Finset.univ)
    (fun z (_ : z ∈ (Finset.univ : Finset Y)) => hnn z) (Finset.mem_univ y)
  rw [hz] at hh
  have he : (s y : ℝ) = 2 := by linarith only [hh, hnn y]
  exact_mod_cast he

theorem pxHitWeight {X : Type*} (S : Finset X) (w u : X → ℝ) (t : ℝ)
    (hS : S.card ≤ 2) (hu : ∀ x ∈ S, u x = 1 ∨ u x = -1)
    (ht : t ≠ 1 ∧ t ≠ -1)
    (hw : ∑ x ∈ S, w x = 1) (hm : ∑ x ∈ S, w x * u x = t)
    (x : X) (hx : x ∈ S) :
    2*w x = 1 + u x*t := by
  classical
  have hother : ∃ z ∈ S, u z ≠ u x := by
    by_contra! h
    have he : t = u x := calc
      t = ∑ z ∈ S, w z * u z := hm.symm
      _ = ∑ z ∈ S, w z * u x := Finset.sum_congr rfl fun z hz => by rw [h z hz]
      _ = u x := by rw [← Finset.sum_mul, hw, one_mul]
    rcases hu x hx with h₁ | h₂
    · exact ht.1 (he.trans h₁)
    · exact ht.2 (he.trans h₂)
  obtain ⟨z, hz, hzu⟩ := hother
  have hxz : x ≠ z := fun e => hzu (congrArg u e.symm)
  have hsub : ({x,z} : Finset X) ⊆ S := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have he : ({x,z} : Finset X) = S :=
    Finset.eq_of_subset_of_card_le hsub (by simpa [hxz] using hS)
  have h₁ : w x + w z = 1 := by simpa [← he, hxz] using hw
  have h₂ : w x*u x + w z*u z = t := by simpa [← he, hxz] using hm
  rcases hu x hx with h | h <;> rcases hu z hz with g | g <;>
    rw [h, g] at h₂ hzu <;> rw [h] <;> first | contradiction | linarith only [h₁,h₂]

private theorem pxSignDivAbs (v : ℝ) : vcG v = v / |v| := by
  rcases lt_trichotomy v 0 with h | h | h
  · simp [vcG, thresholdSign, h.ne, not_le.mpr h, abs_of_neg h]
  · simp [h, vcG]
  · simp [vcG, thresholdSign, h.ne', h.le, abs_of_pos h]

theorem pxFrozenSign {X : Type*} (S : Finset X) (w u p parity : X → ℝ) (L t : ℝ)
    (hS : S.card ≤ 2) (hu : ∀ x ∈ S, u x = 1 ∨ u x = -1)
    (ht : t ≠ 1 ∧ t ≠ -1)
    (hw : ∑ x ∈ S, w x = 1) (hm : ∑ x ∈ S, w x * u x = t)
    (hp : ∀ x, x ∉ S → p x = 0)
    (hval : ∀ x ∈ S, p x = L * parity x * w x)
    (hpar : ∀ x ∈ S, |parity x| = 1) (x : X) :
    vcG (p x) = p x / |L * (1 + u x*t) / 2| := by
  by_cases hx : x ∈ S
  · have hh := pxHitWeight S w u t hS hu ht hw hm x hx
    have he : L * (1 + u x*t) / 2 = L * w x := by rw [← hh]; ring
    have ha : |p x| = |L*w x| := by
      rw [hval x hx, abs_mul, abs_mul, hpar x hx, mul_one, abs_mul]
    rw [pxSignDivAbs, ha, he]
  · simp [hp x hx, vcG]

-- Once t is frozen the inverse magnitude has only two possible values,
-- even when the locations of the hits depend on every remaining bit.
theorem pxFrozenPolynomial {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) (i : Fin n) (L t : ℝ)
    (hs : ∀ x, vcG (polynomialValue p x) =
      polynomialValue p x / |L * (1 + cubeCoord x i * t) / 2|) :
    ∃ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ d+1 ∧
      ∀ x, polynomialValue q x = vcG (polynomialValue p x) := by
  let a : ℝ := |L*(1+t)/2|⁻¹
  let b : ℝ := |L*(1-t)/2|⁻¹
  let h : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.C ((a+b)/2) + MvPolynomial.C ((a-b)/2) * MvPolynomial.X i
  have hd : h.totalDegree ≤ 1 := by
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · simp
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      simp
  refine ⟨p*h, (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp hd), ?_⟩
  intro x
  rw [hs, div_eq_mul_inv]
  change MvPolynomial.eval (cubeCoord x) (p*h) = _
  rw [map_mul]
  apply congrArg (polynomialValue p x * ·)
  cases hx : x i <;>
    simp [h, cubeCoord, hx, a, b, sub_eq_add_neg] <;> ring
```

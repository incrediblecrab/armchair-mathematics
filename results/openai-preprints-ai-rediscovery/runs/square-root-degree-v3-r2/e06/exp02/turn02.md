```lean
namespace SwitchScore

abbrev I := Fin 16

def Pins (p m : Finset I) (x : Cube I) : Prop :=
  (∀ i ∈ p, x i = false) ∧ (∀ i ∈ m, x i = true)

noncomputable def wt (p m : Finset I) (x : Cube I) : ℝ := by
  classical
  exact if Pins p m x then 1 else 0

noncomputable def term (p m t : Finset I) (x : Cube I) : ℝ :=
  wt p m x * character t x

def opp (x : Cube I) : Cube I := fun i => !(x i)

noncomputable def step (f : Cube I → ℝ) (p m t : Finset I) (a : ℝ)
    (x : Cube I) : ℝ :=
  f x - (2 * a) * (term p m t x - term p m t (opp x))

private theorem wt_toggle {p m : Finset I} {j : I} (hp : j ∉ p) (hm : j ∉ m)
    (x : Cube I) : wt p m (cutToggle j x) = wt p m x := by
  classical
  have fix (s : Finset I) (hs : j ∉ s) (i : I) (hi : i ∈ s) :
      cutToggle j x i = x i := by
    have h : j ≠ i := by rintro rfl; exact hs hi
    simp [cutToggle,h]
  have h : Pins p m (cutToggle j x) ↔ Pins p m x := by
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨fun i hi => (fix p hp i hi).symm.trans (h₁ i hi),
        fun i hi => (fix m hm i hi).symm.trans (h₂ i hi)⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨fun i hi => (fix p hp i hi).trans (h₁ i hi),
        fun i hi => (fix m hm i hi).trans (h₂ i hi)⟩
  simp only [wt, h]

private theorem vanish {p m t : Finset I} {i j : I} (hp : j ∉ p) (hm : j ∉ m)
    (h : (j ∈ t ∧ j ≠ i) ∨ (j ∉ t ∧ j = i)) :
    fourierCoeff (term p m t) {i} = 0 := by
  let G (x : Cube I) := term p m t x * character {i} x
  have hg (x : Cube I) : G (cutToggle j x) = -G x := by
    dsimp only [G, term]
    rw [wt_toggle hp hm, cut_toggle_char, cut_toggle_char]
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,rfl⟩ <;> simp [h₁,*] <;> ring
  have e := (cutToggle j).sum_comp G
  simp_rw [hg, Finset.sum_neg_distrib] at e
  have hz : ∑ x, G x = 0 := by linarith only [e]
  rw [coeffAvg (inferInstance : Fintype (Cube I))]
  change _ * (∑ x, G x) = 0
  rw [hz, mul_zero]

private theorem fixed {p m : Finset I} (i : I) (b : Bool)
    (hf : ∀ x, Pins p m x → x i = b) :
    fourierCoeff (term p m ∅) {i} = average (wt p m) * sign b := by
  classical
  have he (x : Cube I) :
      term p m ∅ x * character {i} x = sign b * wt p m x := by
    by_cases h : Pins p m x
    · simp [term, character, wt, h, hf x h]
    · simp [term, wt, h]
  rw [coeffAvg (inferInstance : Fintype (Cube I))]
  simp_rw [he]
  rw [cut_avg_scale, mul_comm]

theorem term_coeff (p m t : Finset I) (hd : Disjoint p m)
    (htp : Disjoint t p) (htm : Disjoint t m) (i : I) :
    fourierCoeff (term p m t) {i} = average (wt p m) *
      (if t = ∅ then
        ((if i ∈ p then 1 else 0) - (if i ∈ m then 1 else 0))
       else if t = {i} then 1 else 0) := by
  classical
  by_cases he : t = ∅
  · subst t
    by_cases hp : i ∈ p
    · have hm := Finset.disjoint_left.mp hd hp
      simpa [hp, hm, sign] using fixed i false (fun x h => h.1 i hp)
    by_cases hm : i ∈ m
    · simpa [hp, hm, sign] using fixed i true (fun x h => h.2 i hm)
    simpa [hp,hm] using
      (vanish (t := (∅ : Finset I)) (i := i) hp hm (Or.inr ⟨by simp,rfl⟩))
  · rw [if_neg he]
    by_cases hi : t = {i}
    · subst t
      rw [if_pos rfl, mul_one, coeffAvg (inferInstance : Fintype (Cube I))]
      simp only [term, mul_assoc, cut_char_self, mul_one]
    rw [if_neg hi, mul_zero]
    obtain ⟨j,hj,hji⟩ : ∃ j ∈ t, j ≠ i := by
      by_contra! h
      apply hi
      obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.mpr he
      ext k
      constructor
      · intro hk
        exact Finset.mem_singleton.mpr (h k hk)
      · intro hk
        rw [Finset.mem_singleton.mp hk, ← h b hb]
        exact hb
    exact vanish (Finset.disjoint_left.mp htp hj) (Finset.disjoint_left.mp htm hj)
      (Or.inl ⟨hj,hji⟩)

def direction (p m t : Finset I) : ℝ :=
  if t = ∅ then (p.card : ℝ) - m.card else if t.card = 1 then 1 else 0

theorem term_score (p m t : Finset I) (hd : Disjoint p m)
    (htp : Disjoint t p) (htm : Disjoint t m) :
    singletonSum (term p m t) = average (wt p m) * direction p m t := by
  classical
  unfold singletonSum
  simp_rw [term_coeff p m t hd htp htm]
  rw [← Finset.mul_sum]
  congr 1
  by_cases he : t = ∅
  · subst t
    have cardSum (s : Finset I) :
        (∑ i : I, (if i ∈ s then (1 : ℝ) else 0)) = s.card := by
      rw [← Finset.sum_filter]
      simp
    simp [direction, Finset.sum_sub_distrib, cardSum]
  · by_cases h : t.card = 1
    · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp h
      simp [direction]
    · have hn (i : I) : t ≠ {i} := by rintro rfl; simp at h
      simp [direction, he,h,hn]

private theorem sub_score (f g : Cube I → ℝ) :
    singletonSum (fun x => f x - g x) = singletonSum f - singletonSum g := by
  unfold singletonSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [coeffAvg (inferInstance : Fintype (Cube I)), average, sub_mul,
    Finset.sum_sub_distrib, mul_sub]

private theorem scale_score (a : ℝ) (f : Cube I → ℝ) :
    singletonSum (fun x => a * f x) = a * singletonSum f := by
  simp only [singletonSum, pack_coeff_scale, Finset.mul_sum]

private theorem opp_score (u : Cube I → ℝ) :
    singletonSum (fun x => u (opp x)) = -singletonSum u := by
  unfold singletonSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simpa [opp, character, sign, delayReflect] using
    (delay_reflect_laws u (fun _ => true)).2 {i}

theorem step_score (f : Cube I → ℝ) (p m t : Finset I) (a : ℝ)
    (hd : Disjoint p m) (htp : Disjoint t p) (htm : Disjoint t m) :
    singletonSum (step f p m t a) =
      singletonSum f - 4 * a * average (wt p m) * direction p m t := by
  unfold step
  rw [sub_score, scale_score, sub_score, opp_score, term_score p m t hd htp htm]
  ring

end SwitchScore
```

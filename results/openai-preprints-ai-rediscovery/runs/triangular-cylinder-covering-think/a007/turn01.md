```lean
/-- Removing portions of the opposite-edge matching on a height window of length
`≤ 2 / (1 + h^2)` reduces the repair problem to covering a Euclidean ball.
The two filler bases cost exactly the disk area minus the deleted area.
For the regular tetrahedron (`h = √2`) the window can have length `2/3`. -/
theorem opposite_matching_window_ball_completion
    (h a b : ℝ) (hh : 0 < h) (ha : a ≤ 1/2) (hb : 1/2 ≤ b)
    (hlen : (1+h^2)*(b-a) ≤ 2)
    (E F : Set (ℝ × ℝ)) (mE : MeasurableSet E) (mF : MeasurableSet F)
    (hE : ∀ p ∈ E, a ≤ p.2/h ∧ p.2/h ≤ 1/2 ∧ |p.1| ≤ p.2/h)
    (hF : ∀ p ∈ F, 1/2 < p.2/h ∧ p.2/h ≤ b ∧ |p.1| ≤ 1-p.2/h)
    (U : Set Space)
    (hrepair : ∀ z : Space, |z 0| ≤ 1-z 2/h → |z 1| ≤ z 2/h →
      ((z 1, z 2) ∈ E ∨ (z 0, z 2) ∈ F) → z ∈ U) :
    ∃ (o R₂ : ℝ) (A B : Set (ℝ × ℝ)), 0 < R₂ ∧
      MeasurableSet A ∧ MeasurableSet B ∧
      volume A + volume B + (volume E + volume F) =
        volume {p : ℝ × ℝ | p.1^2 + (p.2-o)^2 ≤ R₂} ∧
      ∀ z : Space, (z 0)^2 + (z 1)^2 + (z 2-o)^2 ≤ R₂ →
        (z 1, z 2) ∈ A ∨ (z 0, z 2) ∈ B ∨ z ∈ U := by
  let k := 1+h^2
  let l := k*(b-1/2)-1
  let w := fun t : ℝ => 1/4 + l*(t-1/2) - h^2*(t-1/2)^2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  change k*(b-a) ≤ 2 at hlen
  have hl₁ : -1 ≤ l := by
    dsimp only [l]
    linarith only [mul_nonneg hk (sub_nonneg.mpr hb)]
  have hl₂ : l ≤ 1 := by
    dsimp only [l]
    linarith only [hlen, mul_le_mul_of_nonneg_left (sub_le_sub_left ha b) hk]
  have low (t : ℝ) (hat : a ≤ t) (ht : t ≤ 1/2) :
      t^2 ≤ w t ∧ w t ≤ (1-t)^2 := by
    have hp : 0 ≤ 2-k*(b-t) := by
      linarith only [hlen, mul_le_mul_of_nonneg_left (sub_le_sub_left hat b) hk]
    have hq : 0 ≤ 1+l+k*(1/2-t) := by
      linarith only [hl₁, mul_nonneg hk (sub_nonneg.mpr ht)]
    have H := mul_nonneg (sub_nonneg.mpr ht) hp
    have J := mul_nonneg (sub_nonneg.mpr ht) hq
    dsimp only [w, l, k] at H J ⊢
    constructor <;> nlinarith only [H,J]
  have high (t : ℝ) (ht : 1/2 ≤ t) (htb : t ≤ b) :
      (1-t)^2 ≤ w t ∧ w t ≤ t^2 := by
    have hq : 0 ≤ 1-l+k*(t-1/2) := by
      linarith only [hl₂, mul_nonneg hk (sub_nonneg.mpr ht)]
    have H := mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg hk (sub_nonneg.mpr htb))
    have J := mul_nonneg (sub_nonneg.mpr ht) hq
    dsimp only [w, l, k] at H J ⊢
    constructor <;> nlinarith only [H,J]
  let o := h/2 + l/(2*h)
  let R₂ := 1/4 + (l/(2*h))^2
  have heval (s : ℝ) : R₂ - (s-o)^2 = w (s/h) := by
    dsimp only [R₂, o, w]
    field_simp [hh.ne'] <;> ring
  let D := {p : ℝ × ℝ | p.1^2 + (p.2-o)^2 ≤ R₂}
  let L := D ∩ {p : ℝ × ℝ | p.2/h ≤ 1/2}
  have mD : MeasurableSet D := by
    dsimp only [D]
    apply measurableSet_le <;> fun_prop
  have mL : MeasurableSet L := by
    apply mD.inter
    apply measurableSet_le <;> fun_prop
  have eL : E ⊆ L := by
    intro p hp
    obtain ⟨hat,ht,hy⟩ := hE p hp
    have H := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at H
    refine ⟨?_,ht⟩
    change p.1^2 + (p.2-o)^2 ≤ R₂
    linarith only [heval p.2, H, (low _ hat ht).1]
  have fL : F ⊆ D \ L := by
    intro p hp
    obtain ⟨ht,htb,hx⟩ := hF p hp
    have H := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at H
    refine ⟨?_, fun hmem => ht.not_ge hmem.2⟩
    change p.1^2 + (p.2-o)^2 ≤ R₂
    linarith only [heval p.2, H, (high _ ht.le htb).1]
  have partition (s t : Set (ℝ × ℝ)) (mt : MeasurableSet t) (hts : t ⊆ s) :
      volume (s \ t) + volume t = volume s := by
    have hd : Disjoint (s \ t) t := Set.disjoint_left.mpr fun _ hp ht => hp.2 ht
    have he : (s \ t) ∪ t = s := by
      ext p
      by_cases hp : p ∈ t
      · simp [hp, hts hp]
      · simp [hp]
    rw [← measure_union hd mt, he]
  refine ⟨o,R₂,L \ E,(D \ L) \ F,?_,mL.diff mE,(mD.diff mL).diff mF,?_,?_⟩
  · dsimp only [R₂]
    positivity
  · change _ = volume D
    calc
      _ = (volume ((D \ L) \ F) + volume F) +
          (volume (L \ E) + volume E) := by ac_rfl
      _ = volume D := by
        rw [partition _ _ mF fL, partition _ _ mE eL,
          partition D L mL (fun _ hp => hp.1)]
  · intro z hz
    have hxD : (z 0, z 2) ∈ D := by
      change (z 0)^2 + (z 2-o)^2 ≤ R₂
      linarith only [hz, sq_nonneg (z 1)]
    have hyD : (z 1, z 2) ∈ D := by
      change (z 1)^2 + (z 2-o)^2 ≤ R₂
      linarith only [hz, sq_nonneg (z 0)]
    have absBound {x y : ℝ} (hy : 0 ≤ y) (hs : x^2 ≤ y^2) : |x| ≤ y := by
      by_contra! hn
      nlinarith only [sq_abs x, mul_self_lt_mul_self hy hn, hs]
    by_cases ht : z 2/h ≤ 1/2
    · by_cases he : (z 1, z 2) ∈ E
      · obtain ⟨hat,_,hy⟩ := hE _ he
        have hx : (z 0)^2 ≤ (1-z 2/h)^2 := by
          linarith only [hz, sq_nonneg (z 1), heval (z 2), (low _ hat ht).2]
        exact Or.inr (Or.inr (hrepair z (absBound (by linarith only [ht]) hx) hy (.inl he)))
      · exact Or.inl ⟨⟨hyD,ht⟩,he⟩
    · by_cases hf : (z 0, z 2) ∈ F
      · obtain ⟨ht',htb,hx⟩ := hF _ hf
        have hy : (z 1)^2 ≤ (z 2/h)^2 := by
          linarith only [hz, sq_nonneg (z 0), heval (z 2), (high _ ht'.le htb).2]
        exact Or.inr (Or.inr (hrepair z hx (absBound (by linarith only [lt_of_not_ge ht]) hy)
          (.inr hf)))
      · exact Or.inr (Or.inl ⟨⟨hxD,fun hmem => ht hmem.2⟩,hf⟩)
```

```lean
theorem corner_nested_chord_optimum (P N : ℝ) (hP : 0 ≤ P) (hN : 0 ≤ N) :
    IsGreatest {s : ℝ | ∃ a b l : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ l ∧
      a+b+l ≤ 2 ∧ a+l ≤ P ∧ b+l ≤ N ∧ s = a+b+2*l}
      (min (P+N) (2+min 2 (min P N))) := by
  let l := min 2 (min P N)
  have hl : 0 ≤ l := le_min (by norm_num) (le_min hP hN)
  have hl₂ : l ≤ 2 := min_le_left _ _
  have hlP : l ≤ P := (min_le_right _ _).trans (min_le_left _ _)
  have hlN : l ≤ N := (min_le_right _ _).trans (min_le_right _ _)
  let t := min (2-l) (P+N-2*l)
  have ht : 0 ≤ t := le_min (by linarith) (by linarith)
  have ht₂ : t ≤ 2-l := min_le_left _ _
  have htPN : t ≤ P+N-2*l := min_le_right _ _
  let a := min (P-l) t
  have ha : 0 ≤ a := le_min (by linarith) ht
  have hat : a ≤ t := min_le_right _ _
  have haP : a ≤ P-l := min_le_left _ _
  have hb : t-a+l ≤ N := by
    rcases le_total (P-l) t with h | h
    · dsimp [a]; rw [min_eq_left h]; linarith
    · dsimp [a]; rw [min_eq_right h]; linarith
  constructor
  · refine ⟨a, t-a, l, ha, sub_nonneg.mpr hat, hl, by linarith, by linarith, hb, ?_⟩
    change min (P+N) (2+l) = a+(t-a)+2*l
    rcases le_total (2-l) (P+N-2*l) with h | h
    · have he : t = 2-l := min_eq_left h
      rw [min_eq_right (by linarith : 2+l ≤ P+N), he]; ring
    · have he : t = P+N-2*l := min_eq_right h
      rw [min_eq_left (by linarith : P+N ≤ 2+l), he]; ring
  · rintro s ⟨a', b', l', ha', hb', _, h₂, hp, hn, rfl⟩
    have hh : l' ≤ min 2 (min P N) := le_min (by linarith) (le_min (by linarith) (by linarith))
    exact le_min (by linarith) (by linarith)

theorem corner_balanced_ray_cap (p n s : ℝ)
    (hp : 1/2 ≤ p) (hp' : p ≤ 1) (hn : 1/2 ≤ n) (hn' : n ≤ 1)
    (hs : 0 ≤ s) (hprice : s ≤ 1/p + 1/n) :
    (p+n)*s^2 ≤ 16 := by
  have chord (x : ℝ) (hx : 1/2 ≤ x) (hx' : x ≤ 1) : 1/x ≤ 3-2*x := by
    apply (div_le_iff₀ (by linarith : 0 < x)).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')]
  have h : s ≤ 6-2*(p+n) := by linarith only [hprice, chord p hp hp', chord n hn hn']
  have hh := pow_le_pow_left₀ hs h 2
  have H := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ p+n)
  nlinarith only [H, mul_nonneg (sq_nonneg (p+n-1)) (show 0 ≤ 4-(p+n) by linarith)]
```

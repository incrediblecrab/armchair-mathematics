```lean
private theorem repair_hex_det (a b c d A B : ℝ)
    (ha : |a| ≤ A) (hb : |b| ≤ A) (hab : |a+b| ≤ A)
    (hc : |c| ≤ B) (hd : |d| ≤ B) (hcd : |c+d| ≤ B) :
    |a*d-b*c| ≤ A*B := by
  have est (p q x y : ℝ) (hx : |x| ≤ B) (hy : |y| ≤ B) :
      |p*x-q*y| ≤ (|p| + |q|)*B := by
    calc
      _ ≤ |p*x| + |q*y| := abs_sub _ _
      _ = |p| * |x| + |q| * |y| := by rw [abs_mul, abs_mul]
      _ ≤ |p| * B + |q| * B := add_le_add
        (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      _ = _ := by ring
  have sign (x : ℝ) : (0 ≤ x ∧ |x| = x) ∨ (x ≤ 0 ∧ |x| = -x) := by
    rcases le_total 0 x with h | h
    · exact Or.inl ⟨h, abs_of_nonneg h⟩
    · exact Or.inr ⟨h, abs_of_nonpos h⟩
  have h : |a| + |b| ≤ A ∨ |a+b| + |b| ≤ A ∨ |a| + |a+b| ≤ A := by
    rcases sign a with ⟨_,e⟩ | ⟨_,e⟩ <;>
      rcases sign b with ⟨_,f⟩ | ⟨_,f⟩ <;>
      rcases sign (a+b) with ⟨_,g⟩ | ⟨_,g⟩ <;>
      rw [e,f,g] <;> rw [e] at ha <;> rw [f] at hb <;> rw [g] at hab <;>
      first | left; linarith | right; left; linarith | right; right; linarith
  have hB := (abs_nonneg d).trans hd
  rcases h with h | h | h
  · exact (est a b d c hd hc).trans (mul_le_mul_of_nonneg_right h hB)
  · rw [show a*d-b*c = (a+b)*d-b*(c+d) by ring]
    exact (est _ _ _ _ hd hcd).trans (mul_le_mul_of_nonneg_right h hB)
  · rw [show a*d-b*c = a*(c+d)-(a+b)*c by ring]
    exact (est _ _ _ _ hcd hc).trans (mul_le_mul_of_nonneg_right h hB)

theorem repair_square_in_triangle (x y a b c d : ℝ)
    (h : ∀ s ∈ ({-1,1} : Set ℝ), ∀ t ∈ ({-1,1} : Set ℝ),
      0 ≤ x+s*a+t*c ∧ 0 ≤ y+s*b+t*d ∧
        x+s*a+t*c + (y+s*b+t*d) ≤ 1) :
    16*|a*d-b*c| ≤ 1 := by
  have hn : (-1 : ℝ) ∈ ({-1,1} : Set ℝ) := by simp
  have hp : (1 : ℝ) ∈ ({-1,1} : Set ℝ) := by simp
  obtain ⟨hx₁,hy₁,hz₁⟩ := h (-1) hn (-1) hn
  obtain ⟨hx₂,hy₂,hz₂⟩ := h (-1) hn 1 hp
  obtain ⟨hx₃,hy₃,hz₃⟩ := h 1 hp (-1) hn
  obtain ⟨hx₄,hy₄,hz₄⟩ := h 1 hp 1 hp
  have sign (u : ℝ) : |u| = u ∨ |u| = -u := by
    rcases le_total 0 u with h | h
    · exact Or.inl (abs_of_nonneg h)
    · exact Or.inr (abs_of_nonpos h)
  have sup (u v : ℝ) : 2*|u| ≤ |u| + |v| + |u+v| := by
    have H := abs_sub (u+v) v
    rw [add_sub_cancel_right] at H
    linarith
  have sup' (u v : ℝ) : 2*|u+v| ≤ |u| + |v| + |u+v| := by
    linarith [abs_add_le u v]
  let A := (|a| + |b| + |a+b|)/2
  let B := (|c| + |d| + |c+d|)/2
  have H := repair_hex_det a b c d A B
    (by dsimp [A]; linarith [sup a b])
    (by dsimp [A]; linarith [show 2*|b| ≤ |b| + |a| + |a+b| by simpa [add_comm] using sup b a])
    (by dsimp [A]; linarith [sup' a b])
    (by dsimp [B]; linarith [sup c d])
    (by dsimp [B]; linarith [show 2*|d| ≤ |d| + |c| + |c+d| by simpa [add_comm] using sup d c])
    (by dsimp [B]; linarith [sup' c d])
  have X : |a| + |c| ≤ x := by
    rcases sign a with e|e <;> rcases sign c with f|f <;> rw [e,f] <;> linarith
  have Y : |b| + |d| ≤ y := by
    rcases sign b with e|e <;> rcases sign d with f|f <;> rw [e,f] <;> linarith
  have Z : |a+b| + |c+d| ≤ 1-x-y := by
    rcases sign (a+b) with e|e <;> rcases sign (c+d) with f|f <;> rw [e,f] <;> linarith
  have hs : A+B ≤ 1/2 := by dsimp [A,B]; linarith
  have hpos : 0 ≤ A+B := by dsimp [A,B]; positivity
  nlinarith only [H, sq_nonneg (A-B),
    mul_nonneg (show 0 ≤ 1/2-(A+B) by linarith only [hs])
      (show 0 ≤ 1/2+(A+B) by linarith only [hpos])]

open Filter Topology in
theorem repair_forced_contact
    (K C₁ C₂ C₃ : Set Space) (hK : Convex ℝ K) (h₂ : IsClosed C₂) (h₃ : IsClosed C₃)
    (cover : ∀ z ∈ K, z ∈ C₁ ∨ z ∈ C₂ ∨ z ∈ C₃)
    (g : Space →ₗ[ℝ] ℝ) (d : ℝ) (bound : ∀ z ∈ C₁, g z ≤ d)
    (v : Space) (hv : v ∈ K) (escape : d < g v)
    (p : Space) (hp : p ∈ K) (contact : g p = d) (sep : p ∉ C₂) : p ∈ C₃ := by
  let path (t : ℝ) : Space := (1-t) • p + t • v
  have hc : Continuous path := by dsimp [path]; fun_prop
  have ht : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    simpa [path] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, path t ∈ C₂ ∪ C₃ := by
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hlt] with t h₀ h₁
    change 0 < t at h₀
    have hmem : path t ∈ K := hK hp hv (sub_nonneg.mpr h₁.le) h₀.le (by ring)
    rcases cover _ hmem with h | h | h
    · have hbad := bound _ h
      simp only [path, map_add, map_smul, smul_eq_mul, contact] at hbad
      nlinarith only [hbad, mul_pos h₀ (sub_pos.mpr escape)]
    · exact Or.inl h
    · exact Or.inr h
  exact ((h₂.union h₃).mem_of_tendsto ht he).resolve_left sep
```

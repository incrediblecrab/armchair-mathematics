```lean
theorem detrend_pair_propagates (W : ℤ → Prop)
    (hs : ∀ i, (W i ∧ W (i+1)) ↔ (W (i+1) ∧ W (i+2)))
    {k : ℤ} (hk : W k ∧ W (k+1)) (i : ℤ) : W i := by
  let S (j : ℤ) := W j ∧ W (j+1)
  have he (j : ℤ) : S j ↔ S (j+1) := by simpa [S, add_assoc] using hs j
  have walk (n : ℕ) : S (k + n) ∧ S (k - n) := by
    induction n with
    | zero => simpa [S] using And.intro hk hk
    | succ n ih =>
      constructor
      · exact (show k + (↑(n+1) : ℤ) = (k + n) + 1 by omega) ▸ (he _).mp ih.1
      · apply (he _).mpr
        rwa [show k - (↑(n+1) : ℤ) + 1 = k - n by omega]
  cases hd : i - k with
  | ofNat n => exact (show i = k + (n : ℤ) by omega) ▸ (walk n).1.1
  | negSucc n => exact (show i = k - (↑(n+1) : ℤ) by omega) ▸ (walk (n+1)).2.1

theorem detrend_cleared_step {a b c H : ℂ}
    (h : H*a*b*c = a*b - 2*a*c + b*c) :
    (a ≠ 0 ∧ b ≠ 0) ↔ (b ≠ 0 ∧ c ≠ 0) := by
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨hb, fun hc => mul_ne_zero ha hb ?_⟩
    simpa [hc] using h.symm
  · rintro ⟨hb,hc⟩
    refine ⟨fun ha => mul_ne_zero hb hc ?_, hb⟩
    simpa [ha] using h.symm

theorem detrend_P_of_two_cleared_shifts (u v : ℂ) (hu : u.re = 0) (hv : v.re = 0)
    (hsmall : ∀ r : ℝ, 0 < r → ∃ m n : ℤ,
      (m : ℂ)*u + (n : ℂ)*v ≠ 0 ∧ ‖(m : ℂ)*u + (n : ℂ)*v‖ < r)
    (hclear : ∀ h : ℂ, h = u ∨ h = v → ∀ z : ℂ, 1/2 < z.re → z.re < 1 →
      let a := riemannZeta z
      let b := riemannZeta (z+h)
      let c := riemannZeta (z+h+h)
      ∃ H : ℂ, H*a*b*c = a*b - 2*a*c + b*c) : P := by
  apply P_iff_right_half_strip.mpr
  intro s hl ht
  let p (i j : ℤ) := s + (i : ℂ)*u + (j : ℂ)*v
  let W (i j : ℤ) := riemannZeta (p i j) ≠ 0
  have pre (i j : ℤ) : (p i j).re = s.re := by
    simp [p, Complex.add_re, Complex.mul_re, hu, hv]
  have step (i j : ℤ) (h : ℂ) (hh : h = u ∨ h = v) :=
    detrend_cleared_step (Classical.choose_spec (hclear h hh (p i j)
      ((pre i j).symm ▸ hl) ((pre i j).symm ▸ ht)))
  have xx (i j : ℤ) : (W i j ∧ W (i+1) j) ↔ (W (i+1) j ∧ W (i+2) j) := by
    have e₁ : p (i+1) j = p i j + u := by dsimp [p]; push_cast; ring
    have e₂ : p (i+2) j = p i j + u + u := by dsimp [p]; push_cast; ring
    simpa only [W, e₁, e₂] using step i j u (Or.inl rfl)
  have yy (i j : ℤ) : (W i j ∧ W i (j+1)) ↔ (W i (j+1) ∧ W i (j+2)) := by
    have e₁ : p i (j+1) = p i j + v := by dsimp [p]; push_cast; ring
    have e₂ : p i (j+2) = p i j + v + v := by dsimp [p]; push_cast; ring
    simpa only [W, e₁, e₂] using step i j v (Or.inr rfl)
  have isolated (i j : ℤ) : ∃ r : ℝ, 0 < r ∧ ∀ w : ℂ, w ≠ 0 → ‖w‖ < r →
      riemannZeta (p i j + w) ≠ 0 := by
    obtain ⟨r,hr,H⟩ := zeta_isolating_radius ((pre i j).symm ▸ ht)
    refine ⟨r,hr,fun w hw hwr => H _ ?_ ?_⟩
    · simpa [dist_eq_norm] using hwr
    · simpa using hw
  obtain ⟨r₀,h₀,H₀⟩ := isolated 0 0
  obtain ⟨r₁,h₁,H₁⟩ := isolated 1 0
  obtain ⟨r₂,h₂,H₂⟩ := isolated 0 1
  obtain ⟨r₃,h₃,H₃⟩ := isolated 1 1
  obtain ⟨m,n,hw,hr⟩ := hsmall _ (lt_min (lt_min h₀ h₁) (lt_min h₂ h₃))
  obtain ⟨⟨hr₀,hr₁⟩,hr'⟩ := (lt_min_iff.mp hr).imp_left lt_min_iff.mp
  obtain ⟨hr₂,hr₃⟩ := lt_min_iff.mp hr'
  let w := (m : ℂ)*u + (n : ℂ)*v
  have coord (i j : ℤ) : p (m+i) (n+j) = p i j + w := by
    dsimp [p,w]; push_cast; ring
  have good (i j : ℤ) (h : riemannZeta (p i j + w) ≠ 0) : W (m+i) (n+j) := by
    simpa only [W, coord] using h
  have a : W m n := by simpa using good 0 0 (H₀ w hw hr₀)
  have b : W (m+1) n := by simpa using good 1 0 (H₁ w hw hr₁)
  have c : W m (n+1) := by simpa using good 0 1 (H₂ w hw hr₂)
  have d : W (m+1) (n+1) := good 1 1 (H₃ w hw hr₃)
  have row (j : ℤ) := detrend_pair_propagates (fun i => W i j) (fun i => xx i j) (k := m)
  have atZero := detrend_pair_propagates (W 0) (yy 0)
    ⟨row n ⟨a,b⟩ 0, row (n+1) ⟨c,d⟩ 0⟩ 0
  simpa [W,p] using atZero
```

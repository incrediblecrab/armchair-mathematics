```lean
/-- A one-fold lattice bound for two opposite edge directions and one arbitrary
barycentric direction `v`. Taking `k = ∑ j, |v j| / 2`, an edge line costs
one and a `v`-line costs `1/k`. The test set occupies `k` consecutive layers
parallel to a suitably chosen median section of the tetrahedron. -/
set_option maxHeartbeats 2000000 in
theorem oppositeEdge_oblique_lattice_price
    (n k E O : ℕ) (hk : 0 < k)
    (v : Fin 4 → ℤ) (hz : v 0 + v 1 + v 2 + v 3 = 0)
    (hmass : 2 * (k : ℤ) ≤ |v 0| + |v 1| + |v 2| + |v 3|)
    (p d : Fin E → Fin 4 → ℤ) (q : Fin O → Fin 4 → ℤ)
    (hedge : ∀ i, d i = ![1,-1,0,0] ∨ d i = ![0,0,1,-1])
    (hcover : ∀ z : Fin 4 → ℤ, (∀ j, 0 ≤ z j) →
      (∑ j, z j) = 2 * (n : ℤ) + k - 1 →
      (∃ i : Fin E, ∃ r : ℤ, ∀ j, z j = p i j + r * d i j) ∨
      (∃ i : Fin O, ∃ r : ℤ, ∀ j, z j = q i j + r * v j)) :
    k * (n + 1)^2 ≤ E * k + O := by
  classical
  let u : Fin 4 → ℤ := ![1,-1,0,0]
  let w : Fin 4 → ℤ := ![0,0,1,-1]
  have hcross :
      (k : ℤ) ≤ |v 0 - v 2| ∨ (k : ℤ) ≤ |v 0 - v 3| ∨
      (k : ℤ) ≤ |v 1 - v 2| ∨ (k : ℤ) ≤ |v 1 - v 3| := by
    by_contra hn
    simp only [not_or, not_le, abs_lt] at hn
    rcases le_total 0 (v 0) with h₀ | h₀ <;>
      rcases le_total 0 (v 1) with h₁ | h₁ <;>
      rcases le_total 0 (v 2) with h₂ | h₂ <;>
      rcases le_total 0 (v 3) with h₃ | h₃ <;>
      simp_all only [abs_of_nonneg, abs_of_nonpos] <;> omega
  obtain ⟨σ, hgap, hu, hw⟩ :
      ∃ σ : Equiv.Perm (Fin 4), (k : ℤ) ≤ |v (σ 0) - v (σ 2)| ∧
        u (σ 0) ≠ u (σ 2) ∧ w (σ 0) ≠ w (σ 2) := by
    rcases hcross with h | h | h | h
    · exact ⟨Equiv.refl _, h, by decide, by decide⟩
    · refine ⟨Equiv.swap 2 3, ?_, by decide, by decide⟩
      simpa (config := { decide := true }) [Equiv.swap_apply_def] using h
    · refine ⟨Equiv.swap 0 1, ?_, by decide, by decide⟩
      simpa (config := { decide := true }) [Equiv.swap_apply_def] using h
    · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3), ?_, by decide, by decide⟩
      simpa (config := { decide := true }) [Equiv.swap_apply_def] using h

  let X := Fin k × Fin (n+1) × Fin (n+1)
  let s (x : X) : ℤ := x.1.val
  let a (x : X) : ℤ := x.2.1.val
  let b (x : X) : ℤ := x.2.2.val
  let t (x : X) := min (a x) (b x)
  let N : ℤ := 2 * (n : ℤ) + k - 1
  let raw (x : X) : Fin 4 → ℤ :=
    ![t x + s x, (n : ℤ) - t x + a x - b x, t x,
      N - ((n : ℤ) + t x + a x - b x + s x)]
  let F (x : X) (j : Fin 4) := raw x (σ.symm j)
  have fval (x : X) (j : Fin 4) : F x (σ j) = raw x j := by simp [F]
  have layer (x : X) : F x (σ 0) - F x (σ 2) = s x := by
    simp only [fval]
    change t x + s x - t x = s x
    ring
  have hpos (x : X) (j : Fin 4) : 0 ≤ raw x j := by
    have ha₀ : 0 ≤ a x := by dsimp [a]; positivity
    have hb₀ : 0 ≤ b x := by dsimp [b]; positivity
    have hs₀ : 0 ≤ s x := by dsimp [s]; positivity
    have ha : a x ≤ n := by have H := x.2.1.isLt; dsimp [a]; omega
    have hb : b x ≤ n := by have H := x.2.2.isLt; dsimp [b]; omega
    have hs : s x < k := by exact_mod_cast x.1.isLt
    have ht₀ : 0 ≤ t x := le_min ha₀ hb₀
    have hta : t x ≤ a x := min_le_left _ _
    have htb : t x ≤ b x := min_le_right _ _
    fin_cases j
    · change 0 ≤ t x + s x
      omega
    · change 0 ≤ (n : ℤ) - t x + a x - b x
      omega
    · exact ht₀
    · change 0 ≤ N - ((n : ℤ) + t x + a x - b x + s x)
      dsimp only [N]
      omega
  have hsum (x : X) : (∑ j, F x j) = N := by
    calc
      (∑ j, F x j) = ∑ j, raw x j := Equiv.sum_comp σ.symm (raw x)
      _ = N := by simp [raw, Fin.sum_univ_succ] <;> ring
  have injF : Function.Injective F := by
    intro x y he
    have H (j : Fin 4) : raw x j = raw y j := by
      simpa only [fval] using congrFun he (σ j)
    have ht : t x = t y := H 2
    have hs' : t x + s x = t y + s y := H 0
    have hd' : (n : ℤ) - t x + a x - b x = (n : ℤ) - t y + a y - b y := H 1
    have hs : s x = s y := by omega
    have hd : a x - b x = a y - b y := by omega
    have hab : a x = a y ∧ b x = b y := by
      simp only [t, min_def] at ht
      split_ifs at ht <;> omega
    obtain ⟨ha,hb⟩ := hab
    dsimp only [s] at hs
    dsimp only [a] at ha
    dsimp only [b] at hb
    apply Prod.ext
    · apply Fin.ext
      omega
    · apply Prod.ext <;> apply Fin.ext <;> omega

  have diff {x y : X} {P D : Fin 4 → ℤ} {r l : ℤ}
      (hx : ∀ j, F x j = P j + r * D j) (hy : ∀ j, F y j = P j + l * D j) :
      s x - s y = (r-l) * (D (σ 0) - D (σ 2)) := by
    calc
      _ = (F x (σ 0) - F x (σ 2)) - (F y (σ 0) - F y (σ 2)) := by rw [layer, layer]
      _ = _ := by simp only [hx, hy]; ring
  let L := (Fin E × Fin k) ⊕ Fin O
  let R (x : X) (line : L) : Prop :=
    match line with
    | .inl (i,h) => x.1 = h ∧ ∃ r : ℤ, ∀ j, F x j = p i j + r * d i j
    | .inr i => ∃ r : ℤ, ∀ j, F x j = q i j + r * v j
  have hits (x : X) : ∃ line : L, R x line := by
    rcases hcover (F x) (fun j => hpos x (σ.symm j)) (hsum x) with
      ⟨i,r,hr⟩ | ⟨i,r,hr⟩
    · exact ⟨.inl (i,x.1), rfl, r, hr⟩
    · exact ⟨.inr i, r, hr⟩
  have uniqueHit (line : L) (x y : X) : R x line → R y line → x = y := by
    cases line with
    | inl ih =>
      obtain ⟨i,h⟩ := ih
      rintro ⟨hx,r,hr⟩ ⟨hy,l,hl⟩
      have hs : s x = s y := congrArg (fun z : Fin k => (z.val : ℤ)) (hx.trans hy.symm)
      have hd : d i (σ 0) ≠ d i (σ 2) := by
        rcases hedge i with he | he
        · rw [he]; exact hu
        · rw [he]; exact hw
      have H := diff hr hl
      rw [hs, sub_self] at H
      have hrl := sub_eq_zero.mp ((mul_eq_zero.mp H.symm).resolve_right (sub_ne_zero.mpr hd))
      apply injF
      funext j
      rw [hr j, hl j, hrl]
    | inr i =>
      rintro ⟨r,hr⟩ ⟨l,hl⟩
      have hs : |s x - s y| < (k : ℤ) := by
        have hx := x.1.isLt
        have hy := y.1.isLt
        dsimp only [s]
        rw [abs_lt]
        constructor <;> omega
      rw [diff hr hl, abs_mul] at hs
      have hrl : r = l := by
        by_contra hn
        have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
        have hone : (1 : ℤ) ≤ |r-l| := by omega
        have H := mul_le_mul_of_nonneg_right hone (abs_nonneg (v (σ 0) - v (σ 2)))
        rw [one_mul] at H
        exact (not_lt_of_ge (hgap.trans H)) hs
      apply injF
      funext j
      rw [hr j, hl j, hrl]
  choose sel hsel using hits
  have hinj : Function.Injective sel := by
    intro x y he
    exact uniqueHit (sel y) x y (he ▸ hsel x) (hsel y)
  simpa [X, L, pow_two, Nat.mul_assoc] using Fintype.card_le_of_injective sel hinj
```

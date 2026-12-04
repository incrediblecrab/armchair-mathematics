```lean
namespace FourCycleSat

def row {J : Type*} [Fintype J] (v : J → Fin 4 → ℤ) (s : J → Fin 4) : ℤ :=
  ∑ j, v j (s j)

def occ {J : Type*} (w : J → ℤ) (j : J) (q : Fin 4) : ℤ :=
  if q = 1 then w j else 0

def mag (r : Fin 4) : ℤ := if r = 0 then 4 else if r = 1 then 2 else 0

theorem row_at {J : Type*} [Fintype J] [DecidableEq J] (v : J → Fin 4 → ℤ)
    (j : J) (q : Fin 4) :
    row v (fun i => if i = j then q else 1) =
      row v (fun _ => 1) + v j q - v j 1 := by
  have he (i : J) :
      v i (if i = j then q else 1) - v i 1 =
        if i = j then v j q - v j 1 else 0 := by
    by_cases h : i = j <;> simp [h]
  have hh : row v (fun i => if i = j then q else 1) - row v (fun _ => 1) =
      v j q - v j 1 := by
    unfold row
    rw [← Finset.sum_sub_distrib]
    simp_rw [he]
    simp
  omega

theorem three_saturated {J : Type*} [Fintype J] (w : J → ℤ)
    (hw1 : ∀ j, w j = 0 ∨ w j = 1) (hw : ∑ j, w j = 3)
    (D A : Fin 4 → ℤ) (Q R : J → Fin 4 → ℤ)
    (hQ : ∀ j, Q j 1 = 0) (hR : ∀ j, R j 1 = 0)
    (hb : ∀ r s, |D r + row Q s| + |mag r * (A r + row R s)| +
      4 * row (occ w) s ≤ 12)
    (hcong : ∀ s, ∃ k : ℤ, D 2 + row Q s + 4 * row (occ w) s = 8*k + 4) :
    (∀ r, D r = 0 ∧ mag r * A r = 0) ∧ ∀ j q, R j q = 0 := by
  classical
  have base (r : Fin 4) : D r = 0 ∧ mag r * A r = 0 := by
    have H := hb r (fun _ => 1)
    simp [row, hQ, hR, occ, hw] at H
    have d := abs_nonneg (D r)
    have a := abs_nonneg (mag r * A r)
    exact ⟨abs_eq_zero.mp (le_antisymm (by linarith) d),
      abs_eq_zero.mp (le_antisymm (by linarith) a)⟩
  refine ⟨base, fun j q => ?_⟩
  by_cases hq : q = 1
  · simpa [hq] using hR j
  let s : J → Fin 4 := fun i => if i = j then q else 1
  have evalRow (v : J → Fin 4 → ℤ) (hv : ∀ i, v i 1 = 0) : row v s = v j q := by
    dsimp [s]
    rw [row_at]
    simp [row, hv]
  have ho : row (occ w) s = 3 - w j := by
    dsimp [s]
    rw [row_at]
    simp [row, occ, hw, hq]
  have ha : A 0 = 0 := by
    have H := (base 0).2
    norm_num [mag] at H
    omega
  have H := hb 0 s
  rw [(base 0).1, ha, evalRow Q hQ, evalRow R hR, ho] at H
  simp only [mag, if_pos rfl, zero_add] at H
  obtain ⟨k, hk⟩ := hcong s
  rw [(base 2).1, evalRow Q hQ, ho, zero_add] at hk
  have h1 := le_abs_self (Q j q)
  have h2 := neg_le_abs (Q j q)
  have h3 := le_abs_self (4 * R j q)
  have h4 := neg_le_abs (4 * R j q)
  rcases hw1 j with hz | hz <;> omega

end FourCycleSat
```

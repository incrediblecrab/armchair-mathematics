```lean
-- Pack k tags of individual degree at most two into one exponent.
def hcTagCode : {k : ℕ} → (Fin k → Fin 3) → ℕ
  | 0, _ => 0
  | k + 1, e => (e 0).val + 2 * hcTagCode (fun i : Fin k => e i.succ)

theorem hcTagCode_bound {k : ℕ} (e : Fin k → Fin 3) :
    hcTagCode e + 2 ≤ 2 * 2 ^ k := by
  induction k with
  | zero => simp [hcTagCode]
  | succ k ih =>
    have ht := ih (fun i : Fin k => e i.succ)
    have h0 := (e 0).isLt
    simp only [hcTagCode, pow_succ]
    omega

theorem hcTagCode_middle {k : ℕ} (e : Fin k → Fin 3) :
    hcTagCode e + 1 = 2 ^ k ↔ ∀ i, e i = 1 := by
  induction k with
  | zero => simp [hcTagCode]
  | succ k ih =>
    have ht := ih (fun i : Fin k => e i.succ)
    have h0 := (e 0).isLt
    simp only [hcTagCode, pow_succ]
    constructor
    · intro h
      have ha : (e 0).val = 1 := by omega
      have hb := ht.mp (by omega)
      intro i
      exact Fin.cases (motive := fun j => e j = 1) (Fin.ext ha) hb i
    · intro h
      have ha : (e 0).val = 1 := by rw [h 0]; rfl
      have hb := ht.mpr (fun i => h i.succ)
      omega

theorem hcTagCode_hit {k : ℕ} (e : Fin k → Fin 3) :
    2 ^ k + 1 ∣ hcTagCode e + 2 ↔ ∀ i, e i = 1 := by
  rw [← hcTagCode_middle]
  have hb := hcTagCode_bound e
  constructor
  · rintro ⟨j, hj⟩
    rcases j with _ | j
    · simp at hj
    · rcases j with _ | j
      · rw [Nat.mul_one] at hj
        omega
      · rw [Nat.mul_succ, Nat.mul_succ] at hj
        omega
  · intro h
    have hh : hcTagCode e + 2 = 2 ^ k + 1 := by omega
    rw [hh]

theorem hcTag_character {K : Type*} [Field K] [CharP K 2] {k : ℕ}
    (hk : k ≠ 0) {z : K} (hz : IsPrimitiveRoot z (2 ^ k + 1))
    (e : Fin k → Fin 3) :
    (∑ j ∈ Finset.range (2 ^ k + 1), (z ^ (hcTagCode e + 2)) ^ j) =
      if ∀ i, e i = 1 then 1 else 0 := by
  classical
  by_cases he : ∀ i, e i = 1
  · have h1 := (hz.pow_eq_one_iff_dvd _).2 ((hcTagCode_hit e).2 he)
    have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
    simp [he, h1, h2, hk]
  · have hn : z ^ (hcTagCode e + 2) ≠ 1 :=
      fun h => he ((hcTagCode_hit e).1 ((hz.pow_eq_one_iff_dvd _).1 h))
    have hp : (z ^ (hcTagCode e + 2)) ^ (2 ^ k + 1) = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have hm := geom_sum_mul (z ^ (hcTagCode e + 2)) (2 ^ k + 1)
    rw [hp, sub_self] at hm
    exact (if_neg he).symm ▸ (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hn)
```

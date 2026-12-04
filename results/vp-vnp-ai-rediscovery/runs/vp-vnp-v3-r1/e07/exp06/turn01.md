```lean
def satPack : {k : ℕ} → (Fin k → ℕ) → ℕ → ℕ
  | 0, _, t => t
  | k + 1, d, t => d 0 + 16 * satPack (fun j : Fin k => d j.succ) t

theorem satPack_unique {k : ℕ} (d e : Fin k → ℕ) (u v : ℕ)
    (hd : ∀ i, d i < 16) (he : ∀ i, e i < 16)
    (h : satPack d u = satPack e v) : d = e ∧ u = v := by
  induction k with
  | zero =>
    exact ⟨Subsingleton.elim _ _, h⟩
  | succ k ih =>
    change d 0 + 16 * satPack (fun j : Fin k => d j.succ) u =
      e 0 + 16 * satPack (fun j : Fin k => e j.succ) v at h
    have hd0 := hd 0
    have he0 := he 0
    have h0 : d 0 = e 0 := by omega
    have ht : satPack (fun j : Fin k => d j.succ) u =
        satPack (fun j : Fin k => e j.succ) v := by omega
    obtain ⟨hs, huv⟩ := ih _ _ (fun j => hd j.succ) (fun j => he j.succ) ht
    exact ⟨funext (Fin.cases h0 (fun j => congrFun hs j)), huv⟩

theorem satPack_add {k : ℕ} (d e : Fin k → ℕ) (u v : ℕ) :
    satPack (fun i => d i + e i) (u + v) = satPack d u + satPack e v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [satPack, ih]
    omega

theorem satPack_zero {k : ℕ} : satPack (fun _ : Fin k => 0) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [satPack, ih]

def satExponent (n m : ℕ) : ((Fin n → ℕ) × (Fin m → ℕ)) →+ ℕ where
  toFun d := satPack d.1 (satPack d.2 0)
  map_zero' := by change satPack _ (satPack _ 0) = 0; rw [satPack_zero, satPack_zero]
  map_add' d e := by
    change satPack (fun i => d.1 i + e.1 i) (satPack (fun j => d.2 j + e.2 j) 0) = _
    rw [show satPack (fun j => d.2 j + e.2 j) 0 =
      satPack d.2 0 + satPack e.2 0 from satPack_add _ _ 0 0, satPack_add]

#check Fintype.prod_sum
#check Finset.prod_univ_sum
#check Finset.prod_sum
#check Polynomial.monomial_mul_monomial
#check Polynomial.coeff_monomial
#check Polynomial.finset_sum_coeff
#check Fintype.sum_prod_type
#check Finset.sum_apply
#check Finset.sum_ite_eq'
#check Fintype.sum_bool
#check Fin.sum_univ_eight
#check Fin.sum_univ_succ
```

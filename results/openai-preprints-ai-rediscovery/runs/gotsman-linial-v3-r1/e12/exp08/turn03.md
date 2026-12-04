```lean
def pcEdge : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def pcHit (j : Fin 10) (v : Fin 16) : ℕ :=
  if v.val.testBit (pcEdge j).1.val = v.val.testBit (pcEdge j).2.val then 0 else 1

def pcOverlap (v w : Fin 16) : ℕ := ∑ j, pcHit j v * pcHit j w

def pcReward : Fin 16 → ℕ :=
  ![0,8,8,8,10,12,12,10,10,12,12,10,10,12,12,10]

set_option maxHeartbeats 2000000 in
theorem pcCutCertificate :
    ∀ v : Fin 16, v ≠ 0 → (∑ j, pcHit j v) ≠ 4 →
      (∑ j, pcHit j v) = 6 ∧ ∃ k : Fin 10, ∀ w : Fin 16,
        (if w = 0 then 0 else 2) + (if w = v then 4 else 0) + pcHit k w ≤
          pcOverlap v w := by decide

theorem pcDegreeTwoRigidity (m : Fin 16 → ℕ) (hm : m 0 = 0)
    (hn : 4 ≤ ∑ v, m v)
    (hsep : ∀ j, 1 ≤ ∑ v, pcHit j v * m v)
    (hcap : ∀ j, (∑ v, pcHit j v * m v) ≤ 2) :
    ∀ v, m v ≠ 0 → (∑ j, pcHit j v) = 4 := by
  intro v hv
  by_contra h
  have hv0 : v ≠ 0 := fun h0 => hv (h0 ▸ hm)
  obtain ⟨hs, k, hk⟩ := pcCutCertificate v hv0 h
  have hbase : (∑ w : Fin 16, (if w = 0 then 0 else 2) * m w) =
      2 * ∑ w, m w := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : w = 0 <;> simp [hw, hm]
  have hdiag : (∑ w : Fin 16, (if w = v then 4 else 0) * m w) = 4 * m v := by
    simp [ite_mul]
  have hlow :
      2 * (∑ w, m w) + 4 * m v + (∑ w, pcHit k w * m w) ≤
        ∑ w, pcOverlap v w * m w := by
    rw [← hbase, ← hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w _
    simpa only [Nat.add_mul] using Nat.mul_le_mul_right (m w) (hk w)
  have hupper : (∑ w, pcOverlap v w * m w) ≤ 12 := by
    calc
      _ = ∑ j, pcHit j v * ∑ w, pcHit j w * m w := by
        simp only [pcOverlap, Finset.sum_mul, Finset.mul_sum, Nat.mul_assoc]
        exact Finset.sum_comm
      _ ≤ ∑ j, pcHit j v * 2 :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hcap j)
      _ = 12 := by rw [← Finset.sum_mul, hs]
  have hkpos := hsep k
  omega

theorem pcDegreeTwoReward (m : Fin 16 → ℕ) (hm : m 0 = 0)
    (hn : 4 ≤ ∑ v, m v)
    (hsep : ∀ j, 1 ≤ ∑ v, pcHit j v * m v)
    (hcap : ∀ j, (∑ v, pcHit j v * m v) ≤ 2) :
    (∑ v, pcReward v * m v) ≤ 10 * ∑ v, m v := by
  have hr : ∀ v, (∑ j, pcHit j v) = 4 → pcReward v ≤ 10 := by decide
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : m v = 0
  · simp [hv]
  · exact Nat.mul_le_mul_right _ (hr v (pcDegreeTwoRigidity m hm hn hsep hcap v hv))
```

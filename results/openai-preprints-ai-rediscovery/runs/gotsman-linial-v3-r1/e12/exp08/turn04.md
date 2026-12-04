```lean
def ptEdge : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def ptHit (j : Fin 10) (v : Fin 16) : ℕ :=
  if v.val.testBit (ptEdge j).1.val = v.val.testBit (ptEdge j).2.val then 0 else 1

def ptReward : Fin 16 → ℕ :=
  ![0,8,8,8,10,12,12,10,10,12,12,10,10,12,12,10]

def ptPrice (j : Fin 10) : ℕ := if j.val < 7 then 2 else 3

theorem ptDual (m r : Fin 16 → ℕ) (p : Fin 10 → ℕ) (D : ℕ)
    (hc : ∀ v, r v ≤ ∑ j, p j * ptHit j v)
    (hcap : ∀ j, (∑ v, ptHit j v * m v) ≤ D) :
    (∑ v, r v * m v) ≤ (∑ j, p j) * D := by
  calc
    _ ≤ ∑ v, (∑ j, p j * ptHit j v) * m v :=
      Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hc v)
    _ = ∑ j, p j * ∑ v, ptHit j v * m v := by
      simp only [Finset.sum_mul, Finset.mul_sum, Nat.mul_assoc]
      exact Finset.sum_comm
    _ ≤ ∑ j, p j * D := Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hcap j)
    _ = _ := by rw [Finset.sum_mul]

def ptOverlap (v w : Fin 16) : ℕ := ∑ j, ptHit j v * ptHit j w

set_option maxHeartbeats 2000000 in
theorem ptCutCertificate :
    ∀ v : Fin 16, v ≠ 0 → (∑ j, ptHit j v) ≠ 4 →
      (∑ j, ptHit j v) = 6 ∧ ∃ k : Fin 10, ∀ w : Fin 16,
        (if w = 0 then 0 else 2) + (if w = v then 4 else 0) + ptHit k w ≤
          ptOverlap v w := by decide

theorem ptDegreeTwoRigidity (m : Fin 16 → ℕ) (hm : m 0 = 0)
    (hn : 4 ≤ ∑ v, m v)
    (hsep : ∀ j, 1 ≤ ∑ v, ptHit j v * m v)
    (hcap : ∀ j, (∑ v, ptHit j v * m v) ≤ 2) :
    ∀ v, m v ≠ 0 → (∑ j, ptHit j v) = 4 := by
  intro v hv
  by_contra h
  have hv0 : v ≠ 0 := fun h0 => hv (h0 ▸ hm)
  obtain ⟨hs, k, hk⟩ := ptCutCertificate v hv0 h
  have hbase : (∑ w : Fin 16, (if w = 0 then 0 else 2) * m w) =
      2 * ∑ w, m w := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : w = 0 <;> simp [hw, hm]
  have hdiag : (∑ w : Fin 16, (if w = v then 4 else 0) * m w) = 4 * m v := by
    simp [ite_mul]
  have hlow :
      2 * (∑ w, m w) + 4 * m v + (∑ w, ptHit k w * m w) ≤
        ∑ w, ptOverlap v w * m w := by
    rw [← hbase, ← hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w _
    simpa only [Nat.add_mul] using Nat.mul_le_mul_right (m w) (hk w)
  have hupper : (∑ w, ptOverlap v w * m w) ≤ 12 := by
    calc
      _ = ∑ j, ptHit j v * ∑ w, ptHit j w * m w := by
        simp only [ptOverlap, Finset.sum_mul, Finset.mul_sum, Nat.mul_assoc]
        exact Finset.sum_comm
      _ ≤ ∑ j, ptHit j v * 2 :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hcap j)
      _ = 12 := by rw [← Finset.sum_mul, hs]; decide
  have hkpos := hsep k
  omega

theorem ptFiveOptimal (m : Fin 16 → ℕ) (D : ℕ) (hm : m 0 = 0)
    (hn : 4 ≤ ∑ v, m v)
    (hsep : ∀ j, 1 ≤ ∑ v, ptHit j v * m v)
    (hcap : ∀ j, (∑ v, ptHit j v * m v) ≤ D) :
    5 * (∑ v, ptReward v * m v)^2 ≤ 529 * D^2 * ∑ v, m v := by
  have hc : ∀ v, ptReward v ≤ ∑ j, ptPrice j * ptHit j v := by decide
  have hp : (∑ j, ptPrice j) = 23 := by decide
  have h₁ := ptDual m ptReward ptPrice D hc hcap
  rw [hp] at h₁
  by_cases hD : 3 ≤ D
  · have hr : ∀ v, ptReward v ≤ 12 := by decide
    have h₂ : (∑ v, ptReward v * m v) ≤ 12 * ∑ v, m v := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hr v)
    have hh := Nat.mul_le_mul h₁ h₂
    have hd : 1380 ≤ 529 * D := by omega
    have he := Nat.mul_le_mul_right (D * ∑ v, m v) hd
    nlinarith only [hh, he]
  · have hc4 : ∀ v : Fin 16, (if v = 0 then 0 else 4) ≤
          ∑ j : Fin 10, 1 * ptHit j v := by decide
    have h₄ := ptDual m (fun v => if v = 0 then 0 else 4) (fun _ => 1) D hc4 hcap
    have he : (∑ v : Fin 16, (if v = 0 then 0 else 4) * m v) =
        4 * ∑ v, m v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v = 0 <;> simp [hv, hm]
    have hten : (∑ _j : Fin 10, (1 : ℕ)) = 10 := by decide
    rw [he, hten] at h₄
    have hd : D = 2 := by omega
    subst D
    by_cases hn5 : 5 ≤ ∑ v, m v
    · nlinarith only [Nat.mul_le_mul h₁ h₁, hn5]
    · have hsize : (∑ v, m v) = 4 := by omega
      have hr : ∀ v, (∑ j, ptHit j v) = 4 → ptReward v ≤ 10 := by decide
      have h₂ : (∑ v, ptReward v * m v) ≤ 10 * ∑ v, m v := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro v _
        by_cases hv : m v = 0
        · simp [hv]
        · exact Nat.mul_le_mul_right _ (hr v (ptDegreeTwoRigidity m hm hn hsep hcap v hv))
      rw [hsize] at h₂ ⊢
      nlinarith only [Nat.mul_le_mul h₂ h₂]

def ptOriginal : Fin 16 → ℕ := ![0,1,1,0,1,0,0,0,1,0,0,0,0,0,0,1]

theorem ptOriginalAttains :
    (∀ j, (∑ v, ptHit j v * ptOriginal v) = 2) ∧
    (∑ v, ptOriginal v) = 5 ∧ (∑ v, ptReward v * ptOriginal v) = 46 ∧
    5 * (∑ v, ptReward v * ptOriginal v)^2 =
      529 * 2^2 * ∑ v, ptOriginal v := by decide
```

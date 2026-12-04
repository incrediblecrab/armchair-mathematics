```lean
namespace AddressCover

variable {I J : Type} [Fintype I] [Fintype J]

private theorem incidence (B : J → Finset I) (w : J → ℝ)
    (load : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ 1) (T : Finset I) :
    (∑ j, w j * ((B j ∩ T).card : ℝ)) ≤ (T.card : ℝ) := by
  classical
  calc
    _ = ∑ j, ∑ i ∈ T, if i ∈ B j then w j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      have eq : T.filter (fun i => i ∈ B j) = B j ∩ T := by
        ext i
        simp [and_comm]
      rw [← Finset.sum_filter, eq]
      simp [mul_comm]
    _ = ∑ i ∈ T, ∑ j, if i ∈ B j then w j else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ T, (1 : ℝ) := Finset.sum_le_sum fun i _ => load i
    _ = _ := by simp

-- Pay one for each address bit D. In the fixed-address slice pay half
-- for each relevant bit A, and another half for each sensitive singleton.
-- The pivot need not be paid for if the slice ignores it.
theorem fractional_bound (f : (I → Bool) → Bool) (x : I → Bool)
    (D A : Finset I)
    (slice : ∀ B : Finset I, Disjoint B D →
      f (flip x B) = f (flip x (B ∩ A)))
    (B : J → Finset I) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hit : ∀ j, f (flip x (B j)) ≠ f x)
    (load : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ 1) :
    2 * (∑ j, w j) ≤ 2 * (D.card : ℝ) + (A.card : ℝ) + (sensitivityAt f x : ℝ) := by
  classical
  let S := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  have price (j : J) :
      2 ≤ 2 * (B j ∩ D).card + (B j ∩ A).card + (B j ∩ S).card := by
    by_cases sep : Disjoint (B j) D
    · have h := hit j
      rw [slice _ sep] at h
      have nz : (B j ∩ A).card ≠ 0 := by
        intro z
        have e : flip x (∅ : Finset I) = x := by funext i; simp [flip]
        rw [Finset.card_eq_zero.mp z, e] at h
        exact h rfl
      by_cases one : (B j ∩ A).card = 1
      · obtain ⟨i, eq⟩ := Finset.card_eq_one.mp one
        have mem : i ∈ B j ∩ A := by rw [eq]; exact Finset.mem_singleton_self _
        have hs : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [eq] using h⟩
        have pos : 0 < (B j ∩ S).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp mem).1, hs⟩⟩
        omega
      · omega
    · have nz : (B j ∩ D).card ≠ 0 := by
        intro z
        apply sep
        apply Finset.disjoint_left.mpr
        intro i hb hd
        have mem : i ∈ B j ∩ D := Finset.mem_inter.mpr ⟨hb, hd⟩
        rw [Finset.card_eq_zero.mp z] at mem
        exact Finset.notMem_empty i mem
      omega
  have row (j : J) :
      2 * w j ≤ 2 * (w j * ((B j ∩ D).card : ℝ)) +
        w j * ((B j ∩ A).card : ℝ) + w j * ((B j ∩ S).card : ℝ) := by
    have p : (2 : ℝ) ≤ 2 * ((B j ∩ D).card : ℝ) +
        ((B j ∩ A).card : ℝ) + ((B j ∩ S).card : ℝ) := by exact_mod_cast price j
    nlinarith only [mul_nonneg (hw j) (sub_nonneg.mpr p)]
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset J)) (fun j _ => row j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  change _ ≤ 2 * (D.card : ℝ) + (A.card : ℝ) + (S.card : ℝ)
  linarith only [total, incidence B w load D, incidence B w load A, incidence B w load S]

end AddressCover
```

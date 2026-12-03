```lean
namespace WalshOddAnchor

private def bit (v : Bool) : ℤ := if v then -1 else 0

def wal {ι : Type*} (s : Finset ι) (x : Cube ι) : ℤ :=
  ∏ i ∈ s, (1 + 2 * bit (x i))

def cut {ι : Type*} [Fintype ι] (b : Cube ι → ℤ) (s : Finset ι) : ℤ :=
  ∑ x, b x * wal s x

private theorem expand4 {ι : Type*} (s : Finset ι) (v : ι → ℤ) :
    ∃ k : ℤ, (∏ i ∈ s, (1 + 2*v i)) = 1 + 2*(∑ i ∈ s, v i) + 4*k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k + v i * ((∑ j ∈ s, v j) + 2*k), ?_⟩
    rw [Finset.prod_insert hi, Finset.sum_insert hi, hk]
    ring

private theorem cut_expand {ι : Type*} [Fintype ι] (b : Cube ι → ℤ) (s : Finset ι) :
    ∃ k : ℤ, cut b s = (∑ x, b x) +
      2 * (∑ i ∈ s, ∑ x, b x * bit (x i)) + 4*k := by
  classical
  choose k hk using fun x : Cube ι => expand4 s (fun i => bit (x i))
  refine ⟨∑ x, b x * k x, ?_⟩
  have swap : (∑ x, b x * (∑ i ∈ s, bit (x i))) =
      ∑ i ∈ s, ∑ x, b x * bit (x i) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  calc
    cut b s = ∑ x, ((b x + 2*(b x * ∑ i ∈ s, bit (x i))) + 4*(b x * k x)) := by
      apply Finset.sum_congr rfl
      intro x _
      unfold wal
      rw [hk x]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, swap]

-- The *same* signed cube point matches every Walsh cut coordinate mod 4.
theorem anchor {ι : Type*} [Fintype ι] (b : Cube ι → ℤ) (odd : Odd (∑ x, b x)) :
    ∃ (e : ℤ) (y : Cube ι), (e = 1 ∨ e = -1) ∧
      ∀ s, (4 : ℤ) ∣ cut b s - e * wal s y := by
  classical
  let m := ∑ x, b x
  let u := fun i : ι => ∑ x, b x * bit (x i)
  let y : Cube ι := fun i => decide (u i % 2 = 1)
  have parity (i : ι) : 2 ∣ u i - bit (y i) := by
    by_cases h : u i % 2 = 1 <;> simp [y, bit, h] <;> omega
  have ps (s : Finset ι) : 2 ∣ (∑ i ∈ s, u i) - ∑ i ∈ s, bit (y i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => parity i
  have chooseSign : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ 4 ∣ m - e := by
    obtain ⟨a, ha⟩ := odd
    change m = 2*a + 1 at ha
    by_cases h : m % 4 = 1
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  obtain ⟨e, he, hm⟩ := chooseSign
  refine ⟨e, y, he, fun s => ?_⟩
  obtain ⟨k, hk⟩ := cut_expand b s
  change cut b s = m + 2*(∑ i ∈ s, u i) + 4*k at hk
  obtain ⟨l, hl⟩ := expand4 s (fun i => bit (y i))
  change wal s y = _ at hl
  have hp := ps s
  rcases he with rfl | rfl <;> rw [hk, hl] <;> omega

-- A parity kernel charges at least twice the absolute error from this anchor.
theorem charge (z a : ℤ) (ha : a = 1 ∨ a = -1) (h : 4 ∣ z-a) :
    2 * |z-a| ≤ z^2-1 := by
  obtain ⟨k, hk⟩ := h
  rcases ha with rfl | rfl <;> by_cases hp : 0 ≤ k
  all_goals
    first | rw [abs_of_nonneg (by omega)] | rw [abs_of_neg (by omega)]
    by_cases hz : k = 0
    · subst k
      simp_all
      omega
    · have h₁ : 0 ≤ k*(k-1) := by
        rcases le_or_gt k 0 with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
        · exact mul_nonneg (by omega) (by omega)
      have h₂ : 0 ≤ k*(k+1) := by
        rcases le_or_gt k 0 with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
        · exact mul_nonneg (by omega) (by omega)
      have hh := congrArg (fun v : ℤ => v^2) hk
      dsimp only at hh
      nlinarith only [h₁, h₂, hh, hk, sq_nonneg k]

end WalshOddAnchor
```

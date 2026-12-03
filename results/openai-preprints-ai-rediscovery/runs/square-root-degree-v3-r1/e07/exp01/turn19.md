```lean
namespace WalshOddAnchor

private def bit (v : Bool) : ℤ := if v then -1 else 0

def wal {ι : Type*} (s : Finset ι) (x : Cube ι) : ℤ :=
  ∏ i ∈ s, (1 + 2 * bit (x i))

def cut {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Cube ι → ℤ) (s : Finset ι) : ℤ :=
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

private theorem cut_expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Cube ι → ℤ) (s : Finset ι) :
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
      unfold cut
      apply Finset.sum_congr rfl
      intro x _
      unfold wal
      rw [hk x]
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, swap]

theorem anchor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Cube ι → ℤ) (odd : Odd (∑ x, b x)) :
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
  change wal s y = 1 + 2*(∑ i ∈ s, bit (y i)) + 4*l at hl
  obtain ⟨t, ht⟩ := ps s
  obtain ⟨w, hw⟩ := hm
  rcases he with rfl | rfl
  · refine ⟨w+t+k-l, ?_⟩
    rw [hk, hl]
    linarith only [hw, ht]
  · refine ⟨w+t+(∑ i ∈ s, bit (y i))+k+l, ?_⟩
    rw [hk, hl]
    linarith only [hw, ht]

theorem charge (z a : ℤ) (ha : a = 1 ∨ a = -1) (h : 4 ∣ z-a) :
    2 * |z-a| ≤ z^2-1 := by
  obtain ⟨k, hk⟩ := h
  have adj (v : ℤ) : 0 ≤ v*(v-1) := by
    rcases le_or_gt v 0 with hv | hv
    · exact mul_nonneg_of_nonpos_of_nonpos hv (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hz : z = a+4*k := by omega
  rw [hk, hz]
  by_cases hp : 0 ≤ k
  · rw [abs_of_nonneg (show 0 ≤ 4*k by omega)]
    rcases ha with rfl | rfl <;> nlinarith only [adj k, sq_nonneg k]
  · rw [abs_of_neg (show 4*k < 0 by omega)]
    rcases ha with rfl | rfl <;> nlinarith only [adj (-k), sq_nonneg k]

-- For a unit-vector lift V, take g_S = <e V(y), Vhat(S)>.
-- The projection hypothesis is the expansion of ||sum b_x V(x) - e V(y)||² ≥ 0.
-- Thus one parity mixture p repairs every odd cut if the cap holds at every anchor.
theorem parity_repair {κ : Type*} [Fintype κ] (z a : κ → ℤ) (g p : κ → ℝ)
    (raw L : ℝ) (hL : 0 ≤ L) (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hz : ∀ i, 4 ∣ z i - a i)
    (cap : ∀ i, |g i| ≤ L * p i)
    (projection : 1 + 2*(∑ i, g i * ((z i : ℝ) - (a i : ℝ))) ≤ raw) :
    1 ≤ (raw + L * ∑ i, p i * (z i : ℝ)^2) / (1+L) := by
  have one (i : κ) : -2 * (g i * ((z i : ℝ) - (a i : ℝ))) ≤
      L * (p i * ((z i : ℝ)^2 - 1)) := by
    have hc : 2 * |(z i : ℝ) - (a i : ℝ)| ≤ (z i : ℝ)^2 - 1 := by
      exact_mod_cast charge (z i) (a i) (ha i) (hz i)
    have h₁ := neg_abs_le (g i * ((z i : ℝ) - (a i : ℝ)))
    rw [abs_mul] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (cap i) (abs_nonneg ((z i : ℝ) - (a i : ℝ)))
    have h₃ := mul_le_mul_of_nonneg_left hc (mul_nonneg hL (hp i))
    nlinarith only [h₁, h₂, h₃]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => one i)
  simp only [← Finset.mul_sum] at total
  have v : (∑ i, p i * ((z i : ℝ)^2 - 1)) = (∑ i, p i * (z i : ℝ)^2) - 1 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mass]
  rw [v] at total
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [projection, total]

end WalshOddAnchor
```

```lean
namespace CylinderCharge

noncomputable def supportMixOfCharge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Cube ι → ℝ} (p : Finset ι → ℝ) (q c h : ι → ℝ) (τ : ℝ)
    (hp : ∀ s, 0 ≤ p s) (hm : (∑ s, p s) = 1)
    (hs : ∀ s, p s ≠ 0 → fourierCoeff f s ≠ 0)
    (hin : ∀ i, q i = ∑ s : Finset ι, if i ∈ s then p s else 0)
    (keep : ∀ i, fourierCoeff f {i} ≠ 0 → c i = fourierCoeff f {i})
    (charge : ∀ r : ι → ℝ, (∑ i, c i * r i)^2 ≤ τ * ∑ i, h i * r i^2)
    (cap : ∀ i, fourierCoeff f {i} ≠ 0 → τ * h i ≤ q i) :
    FourierSupportMix f := by
  classical
  let a (i : ι) := fourierCoeff f {i}
  have hq (i : ι) : 0 ≤ q i := by
    rw [hin]
    apply Finset.sum_nonneg
    intro s _
    split_ifs
    · exact hp s
    · exact le_rfl
  have bound (r : ι → ℝ) : (∑ i, a i * r i)^2 ≤ ∑ i, q i * r i^2 := by
    let s (i : ι) := if a i = 0 then 0 else r i
    have rew : (∑ i, c i * s i) = ∑ i, a i * r i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases ha : a i = 0
      · simp [s, ha]
      · have hc : c i = a i := keep i ha
        simp [s, ha, hc]
    have H := charge s
    rw [rew, Finset.mul_sum] at H
    refine H.trans (Finset.sum_le_sum ?_)
    intro i _
    by_cases ha : a i = 0
    · simpa [s, ha] using mul_nonneg (hq i) (sq_nonneg (r i))
    · simpa only [s, if_neg ha, ← mul_assoc] using
        mul_le_mul_of_nonneg_right (cap i ha) (sq_nonneg (r i))
  let t (i : ι) := a i / q i
  have fac (i : ι) : a i = q i * t i := by
    by_cases hz : q i = 0
    · have H : a i ^ 2 ≤ q i := by
        simpa [pow_two, mul_ite, ite_mul] using
          bound (fun j => if j = i then 1 else 0)
      rw [hz] at H
      have hz2 := le_antisymm H (sq_nonneg (a i))
      rw [pow_two] at hz2
      have ha : a i = 0 := (mul_eq_zero.mp hz2).elim id id
      simp [ha, hz]
    · dsimp only [t]
      field_simp [hz] <;> ring
  have term (i : ι) : a i * t i = q i * t i^2 := by
    rw [fac i]
    ring
  have he := bound t
  simp only [term] at he
  refine { p := p, q := q, t := t, nonneg := hp, mass := hm,
           supported := hs, inclusion := hin, singleton_eq := fac, energy := ?_ }
  nlinarith only [he, sq_nonneg ((∑ i, q i * t i^2) - 1)]

end CylinderCharge

namespace CylinderSix

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem gate_trade_faces :
    let pc (x : ℕ) := (List.range 6).countP (fun i => x.testBit i)
    let sum64 (g : ℕ → ℤ) := ((List.range 64).map g).sum
    let cut (x : ℕ) : ℤ := match min (pc x) (6 - pc x) with
      | 0 => -112 | 1 => -208 | 2 => 0 | _ => 136
    let gate (x : ℕ) : ℤ :=
      if (0xe0ecea7f01a8c8f8 : ℕ).testBit (x ^^^ 24) then -1 else 1
    sum64 cut = 0 ∧ ∀ m v : Fin 64, (v.val &&& m.val) = v.val →
      let n : ℤ := 2 ^ (6 - pc m.val)
      let s : ℤ := (pc m.val : ℤ) - 2 * (pc v.val : ℤ)
      let u := sum64 fun x => if (x &&& m.val) = v.val then gate x else 0
      let k := sum64 fun x => if (x &&& m.val) = v.val then cut x else 0
      n*k + 69*n*u*s - 52*u^2 ≤ 17*(pc m.val : ℤ)*n^2 := by
  decide +kernel

theorem product_floor (V D : ℝ) (hv : 45/64 ≤ V) (hd : 11/3 ≤ D)
    (trade : 207 ≤ 34*D + 104*V) : 2835/1024 ≤ V*D := by
  by_cases mid : V ≤ 19/24
  · have h₁ := mul_nonneg (sub_nonneg.mpr hv)
        (show 0 ≤ 207 - 104*(V + 45/64) by linarith only [mid])
    have h₂ := mul_nonneg (show 0 ≤ V by linarith only [hv]) (sub_nonneg.mpr trade)
    nlinarith only [h₁, h₂]
  · calc
      _ ≤ (19/24 : ℝ)*(11/3) := by norm_num
      _ ≤ _ := mul_le_mul (le_of_lt (lt_of_not_ge mid)) hd (by norm_num)
        (by linarith only [hv])

end CylinderSix
```

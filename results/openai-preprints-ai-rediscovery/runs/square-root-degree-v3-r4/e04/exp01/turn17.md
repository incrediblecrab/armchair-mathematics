```lean
namespace BiasBarrier

noncomputable def prob {I : Type*} [Fintype I] (g : Cube I → ℝ) (p : I → ℝ) : ℝ := by
  classical
  exact ∑ x : Cube I, ((1 - g x) / 2) * ∏ i, (if x i then p i else 1 - p i)

noncomputable def partialAt {I : Type*} [Fintype I] (g : Cube I → ℝ) (p : I → ℝ)
    (i : I) : ℝ := by
  classical
  exact prob g (Function.update p i 1) - prob g (Function.update p i 0)

noncomputable def supp {I : Type*} [Fintype I] (g : Cube I → ℝ) : Finset (Finset I) := by
  classical
  exact Finset.univ.filter (fun s => fourierCoeff g s ≠ 0)

noncomputable def inc {I : Type*} [Fintype I] (g : Cube I → ℝ) (μ : Finset I → ℝ)
    (i : I) : ℝ := by
  classical
  exact ∑ s ∈ supp g, if i ∈ s then μ s else 0

def Certified {I : Type*} [Fintype I] (g : Cube I → ℝ) (p W : I → ℝ) (B : ℝ) : Prop :=
  ∃ (μ : Finset I → ℝ) (c : I → ℝ),
    (∀ s ∈ supp g, 0 ≤ μ s) ∧ (∑ s ∈ supp g, μ s) = 1 ∧
    (∀ i, |partialAt g p i| * Real.sqrt (W i) = c i * Real.sqrt (inc g μ i)) ∧
    (∑ i, (c i)^2) ≤ B

theorem row_contraction {I : Type*} [Fintype I] {g : Cube I → ℝ} {p W : I → ℝ}
    {B : ℝ} (hc : Certified g p W B) (hW : ∀ i, 0 ≤ W i) (hB : 0 ≤ B)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {K : ℝ}
    (hK : ∀ s ∈ supp g, (∑ i ∈ s, w i) ≤ K) :
    (∑ i, |partialAt g p i| * Real.sqrt (W i * w i)) ≤ Real.sqrt (B * K) := by
  classical
  obtain ⟨μ, c, hμ, hmass, hc, hcs⟩ := hc
  have hp (i : I) : 0 ≤ inc g μ i := by
    unfold inc
    exact Finset.sum_nonneg fun s hs => by split_ifs <;> simp_all
  have ex :
      (∑ i, inc g μ i * w i) = ∑ s ∈ supp g, μ s * ∑ i ∈ s, w i := by
    simp only [inc, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp only [ite_mul, zero_mul, ← Finset.sum_filter]
    simp
  have cost : (∑ i, inc g μ i * w i) ≤ K := by
    rw [ex]
    calc
      _ ≤ ∑ s ∈ supp g, μ s * K :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hK s hs) (hμ s hs)
      _ = K := by rw [← Finset.sum_mul, hmass, one_mul]
  let z (i : I) := Real.sqrt (inc g μ i) * Real.sqrt (w i)
  have hz (i : I) : z i ^ 2 = inc g μ i * w i := by
    simp [z, mul_pow, Real.sq_sqrt (hp i), Real.sq_sqrt (hw i)]
  have he (i : I) : |partialAt g p i| * Real.sqrt (W i * w i) = c i * z i := by
    rw [Real.sqrt_mul (hW i), ← mul_assoc, hc i, mul_assoc]
  simp_rw [he]
  have cs : (∑ i, c i * z i)^2 ≤ (∑ i, (c i)^2) * ∑ i, (z i)^2 := by
    first | exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c z | exact?
  have hzs : (∑ i, (z i)^2) ≤ K := by simpa only [hz] using cost
  have hs := cs.trans (mul_le_mul hcs hzs (Finset.sum_nonneg fun i _ => sq_nonneg (z i)) hB)
  calc
    _ ≤ Real.sqrt ((∑ i, c i * z i)^2) := by rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
    _ ≤ _ := Real.sqrt_le_sqrt hs

theorem rates_ordered {J : Type*} [Fintype J] [Nonempty J]
    (I : J → Type*) [∀ j, Fintype (I j)] (t : ∀ j, I j → J)
    (a : ∀ j, I j → ℝ) (ha : ∀ j i, 0 ≤ a j i)
    (b v : J → ℝ) (hb : ∀ j, 0 < b j) (hv : ∀ j, 0 < v j) {λ₀ ρ : ℝ}
    (hl : ∀ j, λ₀ * v j ≤ ∑ i, a j i * v (t j i))
    (hu : ∀ j, (∑ i, a j i * b (t j i)) ≤ ρ * b j) :
    λ₀ ≤ ρ := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset J)
    (fun k => v k / b k) Finset.univ_nonempty
  have h (k : J) : v k ≤ (v j / b j) * b k :=
    (div_le_iff₀ (hb k)).mp (hj k (Finset.mem_univ _))
  have hr : 0 ≤ v j / b j := div_nonneg (hv j).le (hb j).le
  have hh : λ₀ * v j ≤ ρ * v j := calc
    _ ≤ _ := hl j
    _ ≤ ∑ i, a j i * ((v j / b j) * b (t j i)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (ha j i)
    _ = (v j / b j) * ∑ i, a j i * b (t j i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (v j / b j) * (ρ * b j) := mul_le_mul_of_nonneg_left (hu j) hr
    _ = ρ * v j := by field_simp [ne_of_gt (hb j)]
  by_contra! hn
  have := mul_pos (sub_pos.mpr hn) (hv j)
  linarith

end BiasBarrier
```

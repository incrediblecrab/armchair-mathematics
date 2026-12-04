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

theorem inc_nonneg {I : Type*} [Fintype I] {g : Cube I → ℝ} {μ : Finset I → ℝ}
    (hμ : ∀ s ∈ supp g, 0 ≤ μ s) (i : I) : 0 ≤ inc g μ i := by
  classical
  unfold inc
  exact Finset.sum_nonneg fun s hs => by split_ifs <;> simp_all

theorem row_contraction {I : Type*} [Fintype I] {g : Cube I → ℝ} {p W : I → ℝ}
    {B : ℝ} (hc : Certified g p W B) (hW : ∀ i, 0 ≤ W i) (hB : 0 ≤ B)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {K : ℝ}
    (hK : ∀ s ∈ supp g, (∑ i ∈ s, w i) ≤ K) :
    (∑ i, |partialAt g p i| * Real.sqrt (W i * w i)) ≤ Real.sqrt (B * K) := by
  classical
  obtain ⟨μ, c, hμ, hmass, hc, hcs⟩ := hc
  have hp := inc_nonneg hμ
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
  have cs : (∑ i, c i * z i)^2 ≤ (∑ i, (c i)^2) * ∑ i, (z i)^2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c z
  have hzs : (∑ i, (z i)^2) ≤ K := by simpa only [hz] using cost
  have hs := cs.trans (mul_le_mul hcs hzs (Finset.sum_nonneg fun i _ => sq_nonneg (z i)) hB)
  calc
    _ ≤ Real.sqrt ((∑ i, c i * z i)^2) := by rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
    _ ≤ _ := Real.sqrt_le_sqrt hs

theorem rates_ordered {J : Type*} [Fintype J] [Nonempty J]
    (I : J → Type*) [∀ j, Fintype (I j)] (t : ∀ j, I j → J)
    (a : ∀ j, I j → ℝ) (ha : ∀ j i, 0 ≤ a j i)
    (b v : J → ℝ) (hb : ∀ j, 0 < b j) (hv : ∀ j, 0 < v j) {rate ρ : ℝ}
    (hl : ∀ j, rate * v j ≤ ∑ i, a j i * v (t j i))
    (hu : ∀ j, (∑ i, a j i * b (t j i)) ≤ ρ * b j) :
    rate ≤ ρ := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset J)
    (fun k => v k / b k) Finset.univ_nonempty
  have h (k : J) : v k ≤ (v j / b j) * b k :=
    (div_le_iff₀ (hb k)).mp (hj k (Finset.mem_univ _))
  have hr : 0 ≤ v j / b j := div_nonneg (hv j).le (hb j).le
  have hh : rate * v j ≤ ρ * v j := calc
    _ ≤ _ := hl j
    _ ≤ ∑ i, a j i * ((v j / b j) * b (t j i)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (ha j i)
    _ = (v j / b j) * ∑ i, a j i * b (t j i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (v j / b j) * (ρ * b j) := mul_le_mul_of_nonneg_left (hu j) hr
    _ = ρ * v j := by field_simp [ne_of_gt (hb j)] <;> ring
  exact le_of_not_gt fun hn => (not_lt_of_ge hh) (mul_lt_mul_of_pos_right hn (hv j))

theorem certified_rates {J : Type*} [Fintype J] [Nonempty J]
    (I : J → Type*) [∀ j, Fintype (I j)] (t : ∀ j, I j → J)
    (g : ∀ j, Cube (I j) → ℝ) (p W w v : J → ℝ)
    (hW : ∀ j, 0 < W j) (hw : ∀ j, 0 < w j) (hv : ∀ j, 0 < v j)
    (hc : ∀ j, Certified (g j) (fun i => p (t j i)) (fun i => W (t j i)) (W j))
    {rate δ : ℝ} (hrate : 0 ≤ rate) (hδ : 0 ≤ δ)
    (hl : ∀ j, rate * v j ≤
      ∑ i, |partialAt (g j) (fun k => p (t j k)) i| * v (t j i))
    (hd : ∀ j, ∀ s ∈ supp (g j), (∑ i ∈ s, w (t j i)) ≤ δ * w j) :
    rate ^ 2 ≤ δ := by
  let b : J → ℝ := fun j => Real.sqrt (W j * w j)
  have hb (j : J) : 0 < b j := Real.sqrt_pos.2 (mul_pos (hW j) (hw j))
  have hu (j : J) :
      (∑ i, |partialAt (g j) (fun k => p (t j k)) i| * b (t j i)) ≤
        Real.sqrt δ * b j := calc
    _ ≤ Real.sqrt (W j * (δ * w j)) :=
      row_contraction (hc j) (fun i => (hW (t j i)).le) (hW j).le
        (fun i => w (t j i)) (fun i => (hw (t j i)).le) (hd j)
    _ = _ := by
      rw [show W j * (δ * w j) = δ * (W j * w j) by ring, Real.sqrt_mul hδ]
  have hh := rates_ordered I t (fun j i => |partialAt (g j) (fun k => p (t j k)) i|)
    (fun _ _ => abs_nonneg _) b v hb hv hl hu
  nlinarith only [Real.sq_sqrt hδ,
    mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (Real.sqrt_nonneg δ) hrate)]

theorem certified_of_budget {I : Type*} [Fintype I] {g : Cube I → ℝ} {p W : I → ℝ}
    {B : ℝ} (μ : Finset I → ℝ) (hμ : ∀ s ∈ supp g, 0 ≤ μ s)
    (hmass : (∑ s ∈ supp g, μ s) = 1) (hW : ∀ i, 0 ≤ W i)
    (hzero : ∀ i, inc g μ i = 0 → partialAt g p i = 0)
    (hcost : (∑ i, (partialAt g p i)^2 * W i / inc g μ i) ≤ B) :
    Certified g p W B := by
  classical
  let c (i : I) := |partialAt g p i| * Real.sqrt (W i) / Real.sqrt (inc g μ i)
  refine ⟨μ, c, hμ, hmass, ?_, ?_⟩
  · intro i
    by_cases hz : inc g μ i = 0
    · simp [c, hz, hzero i hz]
    · have hp : 0 < inc g μ i := lt_of_le_of_ne (inc_nonneg hμ i) (Ne.symm hz)
      exact (div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 hp))).symm
  · simpa only [c, div_pow, mul_pow, sq_abs, Real.sq_sqrt (hW _),
      Real.sq_sqrt (inc_nonneg hμ _)] using hcost

end BiasBarrier
```

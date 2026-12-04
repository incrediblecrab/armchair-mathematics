```lean
namespace LocalMatching

open _root_.Problem.Problem.DeletionPartner

variable {V : Type} [Fintype V]

set_option maxHeartbeats 2000000 in
theorem residual_bound_le (E : V → V → Prop) {f : V → V → ℚ} {y : V → ℚ}
    (hf : ∀ i j, 0 ≤ f i j) (hout : ∀ i, ∑ j, f i j ≤ y i)
    (hin : ∀ j, ∑ i, f i j ≤ y j) {u : ℚ} (hu : 0 ≤ u)
    (p : V → ℚ) (hp : ∀ i, 0 ≤ p i) :
    u * mass E f - (∑ i, y i * p i) ≤
      mass E (fun i j => f i j * max (u - min u (p i) - (p j - min u (p j))) 0) := by
  classical
  let a (i : V) := min u (p i)
  let b (i : V) := p i - a i
  let c (i j : V) := max (u - a i - b j) 0
  have ha (i : V) : 0 ≤ a i := le_min hu (hp i)
  have hb (i : V) : 0 ≤ b i := sub_nonneg.mpr (min_le_right _ _)
  have h₁ : (∑ i, ∑ j, f i j * a i) ≤ ∑ i, y i * a i := by
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hout i) (ha i)
  have h₂ : (∑ i, ∑ j, f i j * b j) ≤ ∑ j, y j * b j := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hin j) (hb j)
  have hcost : (∑ i, ∑ j, f i j * (a i + b j)) ≤ ∑ i, y i * p i := by
    calc
      _ = (∑ i, ∑ j, f i j * a i) + ∑ i, ∑ j, f i j * b j := by
        simp only [mul_add, Finset.sum_add_distrib]
      _ ≤ (∑ i, y i * a i) + ∑ i, y i * b i := add_le_add h₁ h₂
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [b]
        ring
  have hraw : u * mass E f ≤ mass E (fun i j => f i j * c i j) +
      (∑ i, ∑ j, f i j * (a i + b j)) := by
    unfold mass
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases h : E i j
    · simp only [if_pos h]
      have hle : u - a i - b j ≤ c i j := le_max_left _ _
      have hd : u ≤ c i j + (a i + b j) := by linarith only [hle]
      calc
        u * f i j = f i j * u := mul_comm _ _
        _ ≤ f i j * (c i j + (a i + b j)) := mul_le_mul_of_nonneg_left hd (hf i j)
        _ = _ := mul_add .. 
    · simp only [if_neg h, mul_zero, zero_add]
      exact mul_nonneg (hf i j) (add_nonneg (ha i) (hb j))
  exact sub_le_iff_le_add.mpr (hraw.trans (add_le_add le_rfl hcost))

theorem clean_to_light_le (E : V → V → Prop) {f : V → V → ℚ} {y w : V → ℚ}
    (hf : ∀ i j, 0 ≤ f i j) (hout : ∀ i, ∑ j, f i j ≤ y i)
    (hin : ∀ j, ∑ i, f i j ≤ y j) (d : V) (K : V → Finset V)
    (hw : ∀ j, 0 ≤ w j) (hmin : ∀ j, w d ≤ w j)
    (hone : 1 ≤ mass E f) (hcost : (∑ i, y i * (K i).sum w) < w d) :
    ∃ i k, E i k ∧ 0 < f i k ∧ K i = ∅ ∧
      (K k).sum w < 2 * w d ∧ (K k).card ≤ 1 := by
  classical
  let p (i : V) := (K i).sum w
  have hp (i : V) : 0 ≤ p i := Finset.sum_nonneg (fun j _ => hw j)
  let g (i j : V) :=
    f i j * max (w d - min (w d) (p i) - (p j - min (w d) (p j))) 0
  have hgap : (∑ i, y i * p i) < w d * mass E f :=
    hcost.trans_le (by simpa using mul_le_mul_of_nonneg_left hone (hw d))
  have hpos : 0 < mass E g :=
    (sub_pos.mpr hgap).trans_le (residual_bound_le E hf hout hin (hw d) p hp)
  have hex : ∃ i j, E i j ∧ 0 < g i j := by
    by_contra! h
    have hh : mass E g ≤ 0 := by
      unfold mass
      refine Finset.sum_nonpos (fun i _ => Finset.sum_nonpos (fun j _ => ?_))
      by_cases he : E i j
      · simpa only [if_pos he] using h i j he
      · simp [he]
    exact hpos.not_ge hh
  obtain ⟨i, k, he, hg⟩ := hex
  have hfpos : 0 < f i k := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (le_max_right _ _))) hg
  have hcredit : 0 < w d - min (w d) (p i) - (p k - min (w d) (p k)) := by
    by_contra! hn
    simp [g, max_eq_right hn] at hg
  have htail : p i < w d := by
    by_contra! hn
    rw [min_eq_left hn] at hcredit
    linarith [min_le_right (w d) (p k)]
  have hhead : p k < 2 * w d := by
    have ht : 0 ≤ min (w d) (p i) := le_min (hw d) (hp i)
    linarith [min_le_left (w d) (p k)]
  refine ⟨i, k, he, hfpos, ?_, hhead, ?_⟩
  · by_contra hn
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    exact (not_lt_of_ge ((hmin j).trans
      (Finset.single_le_sum (f := w) (fun v _ => hw v) hj))) htail
  · have hsum : ((K k).card : ℚ) * w d ≤ p k := by
      have hh := Finset.sum_le_sum (s := K k) (fun j _ => hmin j)
      simpa [p, Finset.sum_const, nsmul_eq_mul] using hh
    by_contra! hn
    have hn' : 2 ≤ (K k).card := by omega
    have hn'' : (2 : ℚ) ≤ ((K k).card : ℚ) := by exact_mod_cast hn'
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hn'' (hw d)).trans hsum)) hhead

end LocalMatching
```

```lean
namespace GuardMass

noncomputable def load {I J : Type*} [DecidableEq I] [Fintype J]
    (w : J → ℝ) (D : J → Finset I) (i : I) : ℝ :=
  ∑ a, if i ∈ D a then w a else 0

private theorem load_nonneg {I J : Type*} [DecidableEq I] [Fintype J]
    {w : J → ℝ} (hw : ∀ a, 0 ≤ w a) (D : J → Finset I) (i : I) :
    0 ≤ load w D i := by
  unfold load
  apply Finset.sum_nonneg
  intro a _
  split_ifs <;> simp [hw]

private theorem incidence_swap {I J : Type*} [DecidableEq I] [Fintype I] [Fintype J]
    (w : J → ℝ) (D : J → Finset I) (p : I → ℝ) :
    (∑ a, w a * ∑ i ∈ D a, p i) = ∑ i, p i * load w D i := by
  classical
  calc
    _ = ∑ a, ∑ i : I, if i ∈ D a then w a * p i else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      have hf : Finset.univ.filter (fun i => i ∈ D a) = D a := by
        ext i
        simp
      rw [Finset.mul_sum, ← Finset.sum_filter, hf]
    _ = ∑ i : I, ∑ a : J, if i ∈ D a then w a * p i else 0 := Finset.sum_comm
    _ = _ := by
      simp only [load, Finset.mul_sum, mul_ite, mul_zero, mul_comm]

private def mark {I : Type*} [DecidableEq I] (K : Finset I) (i : I) : ℝ :=
  if i ∈ K then 1 else 0

private theorem mark_nonneg {I : Type*} [DecidableEq I] (K : Finset I) (i : I) :
    0 ≤ mark K i := by
  unfold mark
  split_ifs <;> norm_num

private theorem mark_sum {I : Type*} [DecidableEq I] [Fintype I]
    (K : Finset I) (p : I → ℝ) :
    (∑ i, mark K i * p i) = ∑ i ∈ K, p i := by
  classical
  have hf : Finset.univ.filter (fun i => i ∈ K) = K := by ext i; simp
  simp only [mark, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, hf]

private theorem mark_hit {I : Type*} [DecidableEq I] {U K : Finset I}
    (h : ¬ Disjoint U K) : 1 ≤ ∑ i ∈ U, mark K i := by
  obtain ⟨i, hi, hk⟩ := Finset.not_disjoint_iff.mp h
  calc
    (1 : ℝ) = mark K i := by simp [mark, hk]
    _ ≤ _ := Finset.single_le_sum (fun j _ => mark_nonneg K j) hi

/-- A guard cut that costs at most `c` gives a global fractional bound, even
when the positive blocks overlap. At `s = 3`, `c = 2` and at most two guards
per block, it gives `(W - 3) * (W - 2) ≤ 4 * W` for `W ≥ 2`, excluding `W ≥ 9`. -/
theorem fractional_guard_cut {I J : Type*} [DecidableEq I] [Fintype I] [Fintype J]
    (w : J → ℝ) (B G : J → Finset I) (s c : ℕ)
    (hw : ∀ a, 0 ≤ w a) (hload : ∀ i, load w B i ≤ 1)
    (hfree : ∀ H : Finset I, ∃ T : Finset I, T.card ≤ s ∧
      ∀ a, G a ⊆ H → ¬ Disjoint (B a) (H ∪ T))
    (hcut : ∀ a, ∀ g ∈ G a, ∃ K : Finset I, K.card ≤ c ∧
      ∀ b, ¬ Disjoint (B b) K ∨ ¬ Disjoint (G b) (insert g (B a))) :
    ((∑ a, w a) - (s : ℝ)) * max 0 ((∑ a, w a) - (c : ℝ)) ≤
      2 * ∑ a, w a * ((G a).card : ℝ) := by
  classical
  let W := ∑ a, w a
  change (W - (s : ℝ)) * max 0 (W - (c : ℝ)) ≤ _
  by_cases hc : W ≤ (c : ℝ)
  · rw [max_eq_left (sub_nonpos.mpr hc), mul_zero]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (Nat.cast_nonneg _))
  have hc' : 0 ≤ W - (c : ℝ) := by linarith
  rw [max_eq_right hc']
  let d := (W - (c : ℝ)) / 2
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have cut_cost (K D : Finset I)
      (hit : ∀ b, ¬ Disjoint (B b) K ∨ ¬ Disjoint (G b) D) :
      W ≤ (K.card : ℝ) + ∑ i ∈ D, load w G i := by
    calc
      W ≤ ∑ b, (w b * (∑ i ∈ B b, mark K i) + w b * (∑ i ∈ G b, mark D i)) := by
        apply Finset.sum_le_sum
        intro b _
        have hnB := Finset.sum_nonneg (s := B b) (fun i _ => mark_nonneg K i)
        have hnG := Finset.sum_nonneg (s := G b) (fun i _ => mark_nonneg D i)
        have hone : 1 ≤ (∑ i ∈ B b, mark K i) + ∑ i ∈ G b, mark D i := by
          rcases hit b with h | h
          · linarith [mark_hit h]
          · linarith [mark_hit h]
        simpa only [mul_one, mul_add] using mul_le_mul_of_nonneg_left hone (hw b)
      _ = (∑ i ∈ K, load w B i) + ∑ i ∈ D, load w G i := by
        rw [Finset.sum_add_distrib, incidence_swap, incidence_swap, mark_sum, mark_sum]
      _ ≤ _ := by
        have hK : (∑ i ∈ K, load w B i) ≤ ∑ _i ∈ K, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hload i
        simpa using add_le_add_left hK (∑ i ∈ D, load w G i) |>.trans_eq
          (add_comm _ _)
  let H := Finset.univ.filter fun i => d ≤ load w G i
  obtain ⟨T, hTs, hT⟩ := hfree H
  let p := fun i => load w G i + d * mark T i
  have hp (i : I) : 0 ≤ p i :=
    add_nonneg (load_nonneg hw G i) (mul_nonneg hd (mark_nonneg T i))
  have hprice (a : J) : d ≤ ∑ i ∈ B a, p i := by
    by_cases hit : Disjoint (B a) (H ∪ T)
    · have ex : ∃ g ∈ G a, g ∉ H := by
        by_contra! hh
        exact hT a (fun i hi => hh i hi) hit
      obtain ⟨g, hg, hout⟩ := ex
      have low : load w G g ≤ d := by
        apply le_of_not_ge
        intro h
        exact hout (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨K, hK, hKB⟩ := hcut a g hg
      have hcost := cut_cost K (insert g (B a)) hKB
      have hk : (K.card : ℝ) ≤ c := by exact_mod_cast hK
      have hins : (∑ i ∈ insert g (B a), load w G i) ≤
          load w G g + ∑ i ∈ B a, load w G i := by
        by_cases hm : g ∈ B a
        · rw [Finset.insert_eq_of_mem hm]
          linarith [load_nonneg hw G g]
        · rw [Finset.sum_insert hm]
      calc
        d ≤ ∑ i ∈ B a, load w G i := by
          dsimp only [d] at low ⊢
          linarith
        _ ≤ _ := Finset.sum_le_sum fun i _ =>
          le_add_of_nonneg_right (mul_nonneg hd (mark_nonneg T i))
    · obtain ⟨i, hi, hi'⟩ := Finset.not_disjoint_iff.mp hit
      apply le_trans _ (Finset.single_le_sum (fun j _ => hp j) hi)
      rcases Finset.mem_union.mp hi' with hH | hTin
      · exact le_trans (Finset.mem_filter.mp hH).2
          (le_add_of_nonneg_right (mul_nonneg hd (mark_nonneg T i)))
      · simpa [p, mark, hTin] using
          (le_add_of_nonneg_left (load_nonneg hw G i) : d ≤ load w G i + d)
  have spent : W * d ≤ ∑ i, p i := by
    calc
      W * d = ∑ a, w a * d := by simp only [W, Finset.sum_mul]
      _ ≤ ∑ a, w a * ∑ i ∈ B a, p i :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hprice a) (hw a)
      _ = ∑ i, p i * load w B i := incidence_swap w B p
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        simpa using mul_le_mul_of_nonneg_left (hload i) (hp i)
  have guards : (∑ i, load w G i) = ∑ a, w a * ((G a).card : ℝ) := by
    simpa using (incidence_swap w G (fun _ => (1 : ℝ))).symm
  have marked : (∑ i, mark T i) = (T.card : ℝ) := by
    simpa using mark_sum T (fun _ => (1 : ℝ))
  have cost : (∑ i, p i) = (∑ a, w a * ((G a).card : ℝ)) + d * T.card := by
    calc
      _ = (∑ i, load w G i) + d * ∑ i, mark T i := by
        simp only [p, Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := by rw [guards, marked]
  have hs : (T.card : ℝ) ≤ s := by exact_mod_cast hTs
  have bound := spent.trans (cost.le.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hs hd) _))
  dsimp only [d] at bound
  nlinarith only [bound]

end GuardMass
```

import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


open Filter Topology
open scoped BigOperators

theorem slow_weight_of_hasSum_one (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hsum : HasSum a 1) :
    ∃ w : ℕ → ℝ, w 0 = 1 ∧ Monotone w ∧ Tendsto w atTop atTop ∧
      ∀ s : Finset ℕ, ∑ i ∈ s, w i * a i ≤ 3 := by
  classical
  have hall (s : Finset ℕ) : ∑ i ∈ s, a i ≤ 1 := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum s (fun i _ => ha i)
  have htails (k : ℕ) : ∃ N : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, N ≤ i) →
      ∑ i ∈ s, a i ≤ (1 / 2 : ℝ) ^ k := by
    have hr : 1 - (1 / 2 : ℝ) ^ k < 1 := by
      linarith [show 0 < (1 / 2 : ℝ) ^ k by positivity]
    obtain ⟨N, hN⟩ := (hsum.tendsto_sum_nat.eventually (lt_mem_nhds hr)).exists
    refine ⟨N, fun s hs => ?_⟩
    have hd : Disjoint (Finset.range N) s := Finset.disjoint_left.mpr fun i hi his =>
      (Nat.not_lt_of_ge (hs i his)) (Finset.mem_range.mp hi)
    have hb := hall (Finset.range N ∪ s)
    rw [Finset.sum_union hd] at hb
    change 1 - (1 / 2 : ℝ) ^ k < ∑ i ∈ Finset.range N, a i at hN
    linarith
  choose N hN using htails
  let u (k i : ℕ) : ℝ := if N k ≤ i then 1 else 0
  let E (L i : ℕ) : ℝ := ∑ k ∈ Finset.range L, u k i
  have hu (k i : ℕ) : 0 ≤ u k i := by
    dsimp [u]
    split <;> norm_num
  have hE {L M : ℕ} (h : L ≤ M) (i : ℕ) : E L i ≤ E M i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le h))
      (fun k _ _ => hu k i)
  refine ⟨fun i => 1 + E i i, by simp [E], ?_, ?_, ?_⟩
  · intro i j hij
    apply add_le_add_right
    refine (hE hij i).trans (Finset.sum_le_sum fun k _ => ?_)
    by_cases h : N k ≤ i
    · simp [u, h, h.trans hij]
    · simpa only [u, if_neg h] using hu k j
  · apply tendsto_atTop.2
    intro t
    obtain ⟨K, hK⟩ := exists_nat_ge t
    filter_upwards [eventually_ge_atTop (max K ((Finset.range K).sup N))] with i hi
    have hiK : K ≤ i := (le_max_left _ _).trans hi
    have hs (k : ℕ) (hk : k ∈ Finset.range K) : u k i = 1 :=
      if_pos ((Finset.le_sup (f := N) hk).trans ((le_max_right _ _).trans hi))
    have he : E K i = (K : ℝ) := by
      calc
        _ = ∑ k ∈ Finset.range K, (1 : ℝ) := Finset.sum_congr rfl hs
        _ = _ := by simp
    change t ≤ 1 + E i i
    linarith [hE hiK i]
  · intro s
    let L := s.sup id
    have hrow (k : ℕ) : ∑ i ∈ s, u k i * a i ≤ (1 / 2 : ℝ) ^ k := by
      calc
        _ = ∑ i ∈ s.filter (fun i => N k ≤ i), a i := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : N k ≤ i <;> simp [u, h]
        _ ≤ _ := hN k _ fun i hi => (Finset.mem_filter.mp hi).2
    have hgeo (m : ℕ) :
        (∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k) + 2 * (1 / 2 : ℝ) ^ m = 2 := by
      induction m with
      | zero => norm_num
      | succ m ih => rw [Finset.sum_range_succ, pow_succ]; linarith
    calc
      _ ≤ ∑ i ∈ s, (1 + E L i) * a i := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right
          (by linarith [hE (show i ≤ L from Finset.le_sup (f := id) hi) i]) (ha i)
      _ = (∑ i ∈ s, a i) + ∑ k ∈ Finset.range L, ∑ i ∈ s, u k i * a i := by
        simp only [add_mul, one_mul, E, Finset.sum_mul, Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := s) (t := Finset.range L)]
      _ ≤ 1 + (∑ k ∈ Finset.range L, (1 / 2 : ℝ) ^ k) :=
        add_le_add (hall s) (Finset.sum_le_sum fun k _ => hrow k)
      _ ≤ 3 := by linarith [hgeo L, show 0 ≤ (1 / 2 : ℝ) ^ L by positivity]

theorem unit_has_slow_weight {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℕ ℂ H) (x : H) (hx : ‖x‖ = 1) :
    ∃ w : ℕ → ℝ, w 0 = 1 ∧ Monotone w ∧ Tendsto w atTop atTop ∧
      ∀ s : Finset ℕ, ∑ i ∈ s, w i * ‖(b.repr x) i‖ ^ 2 ≤ 3 := by
  apply slow_weight_of_hasSum_one _ (fun i => sq_nonneg _)
  have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
  simpa [hx] using h



end Problem

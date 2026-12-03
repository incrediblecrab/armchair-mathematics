import Mathlib

namespace Problem

noncomputable def averageDegree {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

def P : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree r → 2 ≤ averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
          (G.indepNum : ℝ)

-- library carried over from clique-free-independence-v3-r1

-- from e01/library/l00
namespace Problem

theorem overlay_choose_product (a b k l : ℕ) :
    a.choose k * b.choose l ≤ (a + b).choose (k + l) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum
    (f := fun ij : ℕ × ℕ => a.choose ij.1 * b.choose ij.2)
    (fun _ _ => Nat.zero_le _)
    (show (k, l) ∈ Finset.HasAntidiagonal.antidiagonal (k + l) by simp)

end Problem

-- from e01/library/l01
namespace Problem

theorem wheel6_choose_tiles (m : ℕ) :
    (Nat.choose 120 39)^m ≤ (120*m).choose (39*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (overlay_choose_product _ _ _ _)

end Problem

-- from e01/library/l02
namespace Problem

set_option maxRecDepth 16384 in
theorem wheel6_exponential_certificate (m : ℕ) (hm : m ≠ 0) :
    3^m * (3025 : ℕ)^(40*m) <
      2^m * 24^(78*m) * (120*m).choose (39*m) := by
  have ht : 3 * (3025 : ℕ)^40 < 2 * 24^78 * Nat.choose 120 39 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 39 ≤ 120)]
    decide
  calc
    _ = (3 * (3025 : ℕ)^40)^m := by simp only [mul_pow, pow_mul]
    _ < (2 * 24^78 * Nat.choose 120 39)^m :=
      (Nat.pow_lt_pow_iff_left hm).mpr ht
    _ = 2^m * 24^(78*m) * (Nat.choose 120 39)^m := by
      simp only [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (wheel6_choose_tiles m)

end Problem

-- from e01/library/l03
namespace Problem

theorem overlay_coeff_bound (p : Polynomial ℕ) (s t : ℕ) :
    p.coeff s * t^s ≤ p.eval t := by
  by_cases hs : s ∈ p.support
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact Finset.single_le_sum (f := fun j => p.coeff j * t^j)
      (fun _ _ => Nat.zero_le _) hs
  · have hz : p.coeff s = 0 := by
      simpa only [Polynomial.mem_support_iff, not_not] using hs
    simp [hz]

end Problem

-- from e01/library/l04
namespace Problem

noncomputable def wheel6Q : Polynomial ℕ :=
  1 + Polynomial.C 6 * Polynomial.X + Polynomial.C 5 * Polynomial.X^2

theorem wheel6_first_moment_numerator (m : ℕ) (hm : m ≠ 0) :
    3^m * ((wheel6Q^(20*m)).coeff (39*m))^2 <
      2^m * (120*m).choose (39*m) := by
  have hv : wheel6Q.eval 24 = 3025 := by norm_num [wheel6Q]
  have hc := overlay_coeff_bound (wheel6Q^(20*m)) (39*m) 24
  rw [Polynomial.eval_pow, hv] at hc
  have hs := pow_le_pow_left' hc 2
  rw [mul_pow, ← pow_mul, ← pow_mul,
    show 39*m*2 = 78*m by omega, show 20*m*2 = 40*m by omega] at hs
  have h := (Nat.mul_le_mul_left (3^m) hs).trans_lt
    (wheel6_exponential_certificate m hm)
  by_contra! hbad
  have hrev := Nat.mul_le_mul_right (24^(78*m)) hbad
  exact (not_lt_of_ge hrev)
    (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h)

end Problem

-- from e01/library/l05
namespace Problem

theorem wheel6_first_moment_rate (m : ℕ) (hm : m ≠ 0) :
    (((wheel6Q^(20*m)).coeff (39*m) : ℚ)^2) /
      ((120*m).choose (39*m) : ℚ) < (2/3 : ℚ)^m := by
  have hn : 0 < (120*m).choose (39*m) := Nat.choose_pos (by omega)
  have hden : (0 : ℚ) < ((120*m).choose (39*m) : ℚ) := by exact_mod_cast hn
  have h3 : 0 < (3 : ℚ)^m := by positivity
  rw [div_pow, div_lt_div_iff₀ hden h3, mul_comm _ ((3 : ℚ)^m)]
  exact_mod_cast wheel6_first_moment_numerator m hm

end Problem

-- from e02/library/l00
theorem thinning_equalized_edge {L : Type*} [DecidableEq L]
    (U V : Finset L) (k : ℕ) (hU : U.card ≤ k) (hV : V.card ≤ k) {q : ℝ}
    (hq : 0 < q) :
    q^(U ∪ V).card * q^(k-U.card) * q^(k-V.card) =
      (q^k)^2 / q^(U ∩ V).card := by
  rw [eq_div_iff (pow_pos hq _).ne', ← pow_add, ← pow_add, ← pow_add, ← pow_mul]
  congr 1
  have := Finset.card_union_add_card_inter U V
  omega

-- from e03/library/l00
private theorem thinning_peel {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (L : ℕ) (W : Finset V) :
    ∃ U ⊆ W, (∀ v ∈ U, L < (F.filter (fun C => C ⊆ U ∧ v ∈ C)).card) ∧
      (F.filter (fun C => C ⊆ W ∧ ¬ C ⊆ U)).card ≤ L * (W.card - U.card) := by
  classical
  by_cases h : ∀ v ∈ W, L < (F.filter (fun C => C ⊆ W ∧ v ∈ C)).card
  · exact ⟨W, fun _ hx => hx, h, by simp⟩
  push_neg at h
  obtain ⟨v, hv, hcost⟩ := h
  obtain ⟨U, hUR, hgood, hpaid⟩ := thinning_peel F L (W.erase v)
  refine ⟨U, fun _ hx => (Finset.mem_erase.mp (hUR hx)).2, hgood, ?_⟩
  have hsub : (F.filter (fun C => C ⊆ W ∧ ¬ C ⊆ U)) ⊆
      (F.filter (fun C => C ⊆ W.erase v ∧ ¬ C ⊆ U)) ∪
      (F.filter (fun C => C ⊆ W ∧ v ∈ C)) := by
    intro C hC
    obtain ⟨hCF, hCW, hCU⟩ := Finset.mem_filter.mp hC
    by_cases hvc : v ∈ C
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hCF, hCW, hvc⟩))
    · apply Finset.mem_union.mpr
      refine Or.inl (Finset.mem_filter.mpr ⟨hCF, ?_, hCU⟩)
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun e => hvc (e ▸ hx), hCW hx⟩
  have hpos : 0 < W.card := Finset.card_pos.mpr ⟨v, hv⟩
  have hu := Finset.card_le_card hUR
  have he := Finset.card_erase_of_mem hv
  have hd : W.card - U.card = ((W.erase v).card - U.card) + 1 := by omega
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add hpaid hcost
    _ = _ := by rw [hd, Nat.mul_succ]
termination_by W.card
decreasing_by
  change (W.erase v).card < W.card
  have hpos : 0 < W.card := Finset.card_pos.mpr ⟨v, hv⟩
  have he := Finset.card_erase_of_mem hv
  omega

theorem thinning_large_core {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (W : Finset V) (L m : ℕ)
    (hn : ∀ C ∈ F, C.Nonempty)
    (hsmall : ∀ A ⊆ W, (F.filter (fun C => C ⊆ A)).card ≤ L * A.card →
      A.card ≤ m) :
    ∃ U ⊆ W, (W \ U).card ≤ m ∧
      ∀ v ∈ U, L < (F.filter (fun C => C ⊆ U ∧ v ∈ C)).card := by
  classical
  obtain ⟨U, hUW, hrich, hlost⟩ := thinning_peel F L W
  refine ⟨U, hUW, hsmall (W \ U) (fun _ hx => (Finset.mem_sdiff.mp hx).1) ?_, hrich⟩
  rw [Finset.card_sdiff_of_subset hUW]
  apply le_trans (Finset.card_le_card ?_) hlost
  intro C hC
  obtain ⟨hCF, hsub⟩ := Finset.mem_filter.mp hC
  obtain ⟨v, hv⟩ := hn C hCF
  exact Finset.mem_filter.mpr ⟨hCF, fun _ hx => (Finset.mem_sdiff.mp (hsub hx)).1,
    fun h => (Finset.mem_sdiff.mp (hsub hv)).2 (h hv)⟩

open scoped BigOperators

/-- Condition a uniform independent set on its trace in `H`. Some trace leaves
an induced subgraph entirely outside `H` whose mean independent-set size is
still small. The loss in independent-set count depends only on the number of
small traces, not on the number of all subsets of `H`. -/
set_option maxHeartbeats 1500000 in
theorem hard_link_trace_descent {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A H : Finset V)
    (m : ℕ) (hm : 0 < m) :
    let F := fun (U : Finset V) => U.powerset.filter
      (fun I => ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (∑ I ∈ F A, I.card) ≤ m * (F A).card →
    ∃ Y ⊆ H, Y ⊆ A ∧ (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) ∧ Y.card ≤ 2 * m ∧
      let W := (A \ H).filter (fun v => ∀ y ∈ Y, ¬ G.Adj v y)
      (F A).card ≤ 2 * (H.powerset.filter (fun Z => Z.card ≤ 2 * m)).card * (F W).card ∧
      (∑ J ∈ F W, (Y.card + J.card)) ≤ 2 * m * (F W).card := by
  classical
  let Ind (I : Finset V) := ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v
  let F (U : Finset V) := U.powerset.filter Ind
  change (∑ I ∈ F A, I.card) ≤ m * (F A).card → _
  intro hmean
  let C := H.powerset
  let slot (Y : Finset V) := (F A).filter (fun I => I ∩ H = Y)
  let wt (Y : Finset V) := ∑ I ∈ slot Y, I.card
  have partitionSum (g : Finset V → ℕ) :
      ∑ Y ∈ C, ∑ I ∈ slot Y, g I = ∑ I ∈ F A, g I := by
    calc
      _ = ∑ Y ∈ C, ∑ I ∈ F A, if I ∩ H = Y then g I else 0 := by
        simp only [slot, Finset.sum_filter]
      _ = ∑ I ∈ F A, ∑ Y ∈ C, if I ∩ H = Y then g I else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro I _
        have hh : I ∩ H ∈ C := Finset.mem_powerset.mpr
          (fun _ hz => (Finset.mem_inter.mp hz).2)
        simp [hh]
  have cnt : ∑ Y ∈ C, (slot Y).card = (F A).card := by
    simpa using partitionSum (fun _ => 1)
  have total : ∑ Y ∈ C, wt Y ≤ m * (F A).card :=
    (partitionSum (fun I => I.card)).le.trans hmean
  have trSub {I Y : Finset V} (he : I ∩ H = Y) : Y ⊆ I := by
    rw [← he]
    exact fun _ hz => (Finset.mem_inter.mp hz).1
  have traceCost (Y : Finset V) : Y.card * (slot Y).card ≤ wt Y := calc
    _ = ∑ _I ∈ slot Y, Y.card := by simp [Nat.mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro I hi
      exact Finset.card_le_card (trSub (Finset.mem_filter.mp hi).2)
  let small := C.filter (fun Y => Y.card ≤ 2 * m)
  let good := C.filter (fun Y => Y.card ≤ 2 * m ∧ wt Y ≤ 2 * m * (slot Y).card)
  let bad := C \ good
  have hgc : good ⊆ C := Finset.filter_subset _ _
  have hgs : good ⊆ small := by
    intro Y hy
    obtain ⟨hc, hs, _⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hc, hs⟩
  have expensive (Y : Finset V) (hy : Y ∈ bad) : 2 * m * (slot Y).card ≤ wt Y := by
    obtain ⟨hyC, hyG⟩ := Finset.mem_sdiff.mp hy
    by_contra! h
    have hs : Y.card ≤ 2 * m := by
      by_contra! hlarge
      exact (not_lt_of_ge ((Nat.mul_le_mul_right _ hlarge.le).trans (traceCost Y))) h
    exact hyG (Finset.mem_filter.mpr ⟨hyC, hs, h.le⟩)
  have paid : m * (2 * ∑ Y ∈ bad, (slot Y).card) ≤ m * (F A).card := calc
    _ = (2 * m) * ∑ Y ∈ bad, (slot Y).card := by ac_rfl
    _ = ∑ Y ∈ bad, 2 * m * (slot Y).card := by rw [Finset.mul_sum]
    _ ≤ ∑ Y ∈ bad, wt Y := Finset.sum_le_sum expensive
    _ ≤ ∑ Y ∈ C, wt Y := Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hz => (Finset.mem_sdiff.mp hz).1) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := total
  have badMass : 2 * (∑ Y ∈ bad, (slot Y).card) ≤ (F A).card := by
    by_contra! h
    exact (not_lt_of_ge paid) (Nat.mul_lt_mul_of_pos_left h hm)
  have hd : Disjoint good bad := by
    apply Finset.disjoint_left.mpr
    intro Y hg hb
    exact (Finset.mem_sdiff.mp hb).2 hg
  have hcover : good ∪ bad = C := by
    ext Y
    by_cases hy : Y ∈ good
    · simp [bad, hy, hgc hy]
    · simp [bad, hy]
  have split : (∑ Y ∈ good, (slot Y).card) + (∑ Y ∈ bad, (slot Y).card) =
      (F A).card := by rw [← Finset.sum_union hd, hcover, cnt]
  have mass : (F A).card ≤ 2 * ∑ Y ∈ good, (slot Y).card := by omega
  have hp : 0 < (F A).card := Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [Ind]⟩⟩
  have hne : good.Nonempty := by
    by_cases he : good = ∅
    · rw [he, Finset.sum_empty, Nat.mul_zero] at mass
      omega
    · exact Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨Y, hy, hmax⟩ := good.exists_max_image (fun Z => (slot Z).card) hne
  have bound : (F A).card ≤ 2 * small.card * (slot Y).card := calc
    _ ≤ 2 * ∑ Z ∈ good, (slot Z).card := mass
    _ ≤ 2 * ∑ _Z ∈ good, (slot Y).card := Nat.mul_le_mul_left _ (Finset.sum_le_sum hmax)
    _ = 2 * (good.card * (slot Y).card) := by simp
    _ ≤ 2 * (small.card * (slot Y).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Finset.card_le_card hgs))
    _ = _ := by ac_rfl
  have hnslot : (slot Y).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    have he : (slot Y).card = 0 := by omega
    rw [he, Nat.mul_zero] at bound
    omega
  obtain ⟨I₀, hi₀⟩ := hnslot
  obtain ⟨hiF, he₀⟩ := Finset.mem_filter.mp hi₀
  have hiA : I₀ ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hiF).1
  have hiInd : Ind I₀ := (Finset.mem_filter.mp hiF).2
  have hYA : Y ⊆ A := fun _ hz => hiA (trSub he₀ hz)
  have hYH : Y ⊆ H := Finset.mem_powerset.mp (hgc hy)
  have hYInd : Ind Y := fun u hu v hv => hiInd u (trSub he₀ hu) v (trSub he₀ hv)
  have hyg : Y.card ≤ 2 * m ∧ wt Y ≤ 2 * m * (slot Y).card :=
    (Finset.mem_filter.mp hy).2
  let W := (A \ H).filter (fun v => ∀ y ∈ Y, ¬ G.Adj v y)
  let addTrace (J : Finset V) := Y ∪ J
  have facts {J : Finset V} (hj : J ∈ F W) {v : V} (hv : v ∈ J) :
      (v ∈ A ∧ v ∉ H) ∧ ∀ y ∈ Y, ¬ G.Adj v y := by
    have hs : J ⊆ W := Finset.mem_powerset.mp (Finset.mem_filter.mp hj).1
    obtain ⟨hh, ha⟩ := Finset.mem_filter.mp (hs hv)
    exact ⟨Finset.mem_sdiff.mp hh, ha⟩
  have fiberEq : slot Y = (F W).image addTrace := by
    ext I
    constructor
    · intro hi
      obtain ⟨hiF', ht⟩ := Finset.mem_filter.mp hi
      have hs : I ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hiF').1
      have hind : Ind I := (Finset.mem_filter.mp hiF').2
      refine Finset.mem_image.mpr ⟨I \ H,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
      · intro v hv
        obtain ⟨hvi, hvH⟩ := Finset.mem_sdiff.mp hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hs hvi, hvH⟩,
          fun y hyy => hind v hvi y (trSub ht hyy)⟩
      · intro a ha b hb
        exact hind a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1
      · change Y ∪ (I \ H) = I
        rw [← ht]
        ext z
        by_cases hz : z ∈ H <;> simp [hz]
    · intro hi
      obtain ⟨J, hj, rfl⟩ := Finset.mem_image.mp hi
      have hiJ : Ind J := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
      · intro v hv
        rcases Finset.mem_union.mp hv with h | h
        · exact hYA h
        · exact (facts hj h).1.1
      · intro a ha b hb e
        rcases Finset.mem_union.mp ha with ha | ha <;>
          rcases Finset.mem_union.mp hb with hb | hb
        · exact hYInd a ha b hb e
        · exact (facts hj hb).2 a ha e.symm
        · exact (facts hj ha).2 b hb e
        · exact hiJ a ha b hb e
      · ext z
        by_cases hzy : z ∈ Y
        · simp [addTrace, hzy, hYH hzy]
        · by_cases hzj : z ∈ J
          · simp [addTrace, hzy, hzj, (facts hj hzj).1.2]
          · simp [addTrace, hzy, hzj]
  have undoTrace (J : Finset V) (hj : J ∈ F W) : addTrace J \ H = J := by
    ext z
    by_cases hz : z ∈ H
    · have hnot : z ∉ J := fun h => (facts hj h).1.2 hz
      simp [hz, hnot]
    · have hnot : z ∉ Y := fun h => hz (hYH h)
      simp [addTrace, hz, hnot]
  have transfer (g : Finset V → ℕ) :
      (∑ I ∈ slot Y, g I) = ∑ J ∈ F W, g (addTrace J) := by
    rw [fiberEq, Finset.sum_image]
    intro J hj L hl he
    calc
      J = addTrace J \ H := (undoTrace J hj).symm
      _ = addTrace L \ H := by rw [he]
      _ = L := undoTrace L hl
  have cardEq : (slot Y).card = (F W).card := by simpa using transfer (fun _ => 1)
  have wtEq : wt Y = ∑ J ∈ F W, (Y.card + J.card) := by
    calc
      _ = ∑ J ∈ F W, (addTrace J).card := transfer (fun I => I.card)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro J hj
        have hdis : Disjoint Y J := by
          apply Finset.disjoint_left.mpr
          intro v hv hjv
          exact (facts hj hjv).1.2 (hYH hv)
        exact Finset.card_union_of_disjoint hdis
  refine ⟨Y, hYH, hYA, hYInd, hyg.1, ?_, ?_⟩
  · change (F A).card ≤ 2 * small.card * (F W).card
    simpa only [cardEq] using bound
  · change (∑ J ∈ F W, (Y.card + J.card)) ≤ 2 * m * (F W).card
    simpa only [wtEq, cardEq] using hyg.2



end Problem

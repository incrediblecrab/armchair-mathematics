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

theorem template_induced_counterexample_seed
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset (Finset V)) (m k L : ℕ)
    (cover : ∀ s : Finset V, s.card = k → G.IsIndepSet (s : Set V) →
      ∃ t ∈ T, s ⊆ t)
    (budget :
      (L + 1) * (∑ t ∈ T, t.card.choose k) *
          (Fintype.card V - k).choose (m - k) +
        ((Finset.univ : Finset (V × V)).filter
          (fun p => G.Adj p.1 p.2)).card *
          (Fintype.card V - 2).choose (m - 2) <
      (L + 1) * (Fintype.card V).choose m) :
    ∃ W : Finset V, W.card = m ∧
      (∀ s ∈ W.powersetCard k, ¬ G.IsIndepSet (s : Set V)) ∧
      ((W.product W).filter (fun p => G.Adj p.1 p.2)).card ≤ L := by
  classical
  let D := (Finset.univ : Finset V).powersetCard m
  let E := (Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)
  let B := T.biUnion (fun t => t.powersetCard k)
  have fiber (s : Finset V) :
      (D.filter (fun W => s ⊆ W)).card ≤
        (Fintype.card V - s.card).choose (m - s.card) := by
    let U := D.filter (fun W => s ⊆ W)
    let R := ((Finset.univ : Finset V) \ s).powersetCard (m - s.card)
    let f (W : U) : R := by
      have hs : s ⊆ W.val := (Finset.mem_filter.mp W.property).2
      have hm : W.val.card = m :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp W.property).1).2
      refine ⟨W.val \ s, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
      · rw [Finset.card_sdiff_of_subset hs, hm]
    have hf : Function.Injective f := by
      intro X Y h
      have he : X.val \ s = Y.val \ s := congrArg Subtype.val h
      apply Subtype.ext
      apply Finset.ext
      intro x
      by_cases hx : x ∈ s
      · exact iff_of_true ((Finset.mem_filter.mp X.property).2 hx)
          ((Finset.mem_filter.mp Y.property).2 hx)
      · have hh : x ∈ X.val \ s ↔ x ∈ Y.val \ s := by rw [he]
        simpa [hx] using hh
    have hc : U.card ≤ R.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
    simpa [U, R, Finset.card_sdiff_of_subset (Finset.subset_univ s)] using hc
  have count_as_sum {Y : Type} (F : Finset Y) (p : Y → Prop) [DecidablePred p] :
      (F.filter p).card = ∑ y ∈ F, if p y then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  have incidences {Y : Type} (F : Finset Y) (a : Y → Finset V) (j : ℕ)
      (hj : ∀ y ∈ F, (a y).card = j) :
      (∑ W ∈ D, (F.filter (fun y => a y ⊆ W)).card) ≤
        F.card * (Fintype.card V - j).choose (m - j) := by
    calc
      _ = ∑ W ∈ D, ∑ y ∈ F, if a y ⊆ W then (1 : ℕ) else 0 := by
        simp only [count_as_sum]
      _ = ∑ y ∈ F, ∑ W ∈ D, if a y ⊆ W then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ = ∑ y ∈ F, (D.filter (fun W => a y ⊆ W)).card := by
        simp only [count_as_sum]
      _ ≤ ∑ _y ∈ F, (Fintype.card V - j).choose (m - j) := by
        apply Finset.sum_le_sum
        intro y hy
        simpa only [hj y hy] using fiber (a y)
      _ = _ := by simp
  have hBc : B.card ≤ ∑ t ∈ T, t.card.choose k := by
    calc
      _ ≤ ∑ t ∈ T, (t.powersetCard k).card := Finset.card_biUnion_le
      _ = _ := by simp
  have hB := incidences B id k (by
    intro s hs
    obtain ⟨t, _, hst⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.mem_powersetCard.mp hst).2)
  have hE := incidences E (fun p => ({p.1, p.2} : Finset V)) 2 (by
    intro p hp
    have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := by
      intro e
      simp [e] at hadj
    simp [hne])
  let cost (W : Finset V) :=
    (L + 1) * (B.filter (fun s => s ⊆ W)).card +
      (E.filter (fun p => ({p.1, p.2} : Finset V) ⊆ W)).card
  have total : (∑ W ∈ D, cost W) < (L + 1) * D.card := by
    calc
      _ = (L + 1) * (∑ W ∈ D, (B.filter (fun s => s ⊆ W)).card) +
            ∑ W ∈ D, (E.filter (fun p => ({p.1, p.2} : Finset V) ⊆ W)).card := by
        simp only [cost, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (L + 1) * ((∑ t ∈ T, t.card.choose k) *
            (Fintype.card V - k).choose (m - k)) +
            E.card * (Fintype.card V - 2).choose (m - 2) :=
        Nat.add_le_add
          (Nat.mul_le_mul_left _ (hB.trans (Nat.mul_le_mul_right _ hBc))) hE
      _ < _ := by simpa [D, E, Nat.mul_assoc] using budget
  have cheap : ∃ W ∈ D, cost W < L + 1 := by
    by_contra! h
    have hh : (∑ _W ∈ D, (L + 1)) ≤ ∑ W ∈ D, cost W := Finset.sum_le_sum h
    exact (not_le_of_gt total) (by simpa [Nat.mul_comm] using hh)
  obtain ⟨W, hW, hw⟩ := cheap
  change (L + 1) * (B.filter (fun s => s ⊆ W)).card +
    (E.filter (fun p => ({p.1, p.2} : Finset V) ⊆ W)).card < L + 1 at hw
  refine ⟨W, (Finset.mem_powersetCard.mp hW).2, ?_, ?_⟩
  · intro s hs hi
    obtain ⟨hsW, hsk⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨t, ht, hst⟩ := cover s hsk hi
    have hb : s ∈ B := Finset.mem_biUnion.mpr
      ⟨t, ht, Finset.mem_powersetCard.mpr ⟨hst, hsk⟩⟩
    have hp : 1 ≤ (B.filter (fun u => u ⊆ W)).card :=
      Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hb, hsW⟩⟩
    have hh := Nat.mul_le_mul_left (L + 1) hp
    rw [Nat.mul_one] at hh
    omega
  · have he : (E.filter (fun p => ({p.1, p.2} : Finset V) ⊆ W)) =
        ((W.product W).filter (fun p => G.Adj p.1 p.2)) := by
      ext p
      simp [E, Finset.insert_subset_iff, and_comm, and_assoc]
    rw [← he]
    omega



end Problem

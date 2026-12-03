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

/-- Thin to bounded degree while destroying only a designated family of triples.
In the blocker approach, the triples can be just the triangles having two
low-overlap neighbors at one vertex; there is no charge for other triangles. -/
theorem thin_away_exceptional_triangles {V : Type*} [Fintype V] [DecidableEq V]
    (E T : Finset (Finset V)) (s D : ℕ) (hs : s ≤ Fintype.card V)
    (hE : ∀ e ∈ E, e.card = 2) (hT : ∀ t ∈ T, t.card = 3) :
    ∃ U : Finset V, U.card ≤ s ∧ (∀ t ∈ T, ¬ t ⊆ U) ∧
      (∀ v ∈ U, (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card ≤ D) ∧
      (Fintype.card V).choose s * ((D + 1) * s) ≤
        (Fintype.card V).choose s * ((D + 1) * U.card) +
        E.card * (Fintype.card V - 2).choose (s - 2) +
        (D + 1) * (T.card * (Fintype.card V - 3).choose (s - 3)) := by
  classical
  let sample := (Finset.univ : Finset V).powersetCard s
  let inside (F : Finset (Finset V)) (A : Finset V) := F.filter (fun e => e ⊆ A)
  let hit (F : Finset (Finset V)) (A : Finset V) (v : V) :=
    F.filter (fun e => v ∈ e ∧ e ⊆ A)
  let cost (A : Finset V) := (inside E A).card + (D + 1) * (inside T A).card
  have supersets (b : Finset V) (r : ℕ) (hb : b.card = r) :
      (sample.filter (fun A => b ⊆ A)).card ≤
        (Fintype.card V - r).choose (s - r) := by
    let C := ((Finset.univ : Finset V) \ b).powersetCard (s - r)
    have hsub : sample.filter (fun A => b ⊆ A) ⊆ C.image (fun z => b ∪ z) := by
      intro A hA
      obtain ⟨ha, hba⟩ := Finset.mem_filter.mp hA
      have hac : A.card = s := (Finset.mem_powersetCard.mp ha).2
      refine Finset.mem_image.mpr ⟨A \ b, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
      · rw [Finset.card_sdiff_of_subset hba, hac, hb]
      · ext x
        by_cases hx : x ∈ b
        · simp [hx, hba hx]
        · simp [hx]
    calc
      _ ≤ (C.image (fun z => b ∪ z)).card := Finset.card_le_card hsub
      _ ≤ C.card := Finset.card_image_le
      _ = _ := by
        dsimp only [C]
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ b),
          Finset.card_univ, hb]
  have incidences (F : Finset (Finset V)) (r : ℕ) (hr : ∀ b ∈ F, b.card = r) :
      ∑ A ∈ sample, (inside F A).card ≤ F.card * (Fintype.card V - r).choose (s - r) := by
    calc
      _ = ∑ A ∈ sample, ∑ b ∈ F, (if b ⊆ A then 1 else 0 : ℕ) := by
        simp [inside, Finset.sum_boole]
      _ = ∑ b ∈ F, ∑ A ∈ sample, (if b ⊆ A then 1 else 0 : ℕ) := Finset.sum_comm
      _ ≤ ∑ _b ∈ F, (Fintype.card V - r).choose (s - r) := by
        apply Finset.sum_le_sum
        intro b hb
        simpa [Finset.sum_boole] using supersets b r (hr b hb)
      _ = _ := by simp [nsmul_eq_mul]
  have splitCost (F : Finset (Finset V)) (A : Finset V) (v : V) :
      (inside F (A.erase v)).card + (hit F A v).card = (inside F A).card := by
    have hd : Disjoint (inside F (A.erase v)) (hit F A v) := by
      apply Finset.disjoint_left.mpr
      intro e he he'
      have h := (Finset.mem_filter.mp he).2 ((Finset.mem_filter.mp he').2.1)
      exact (Finset.mem_erase.mp h).1 rfl
    rw [← Finset.card_union_of_disjoint hd]
    congr 1
    ext e
    simp only [inside, hit, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨he, ha⟩ | ⟨he, _, ha⟩)
      · exact ⟨he, fun z hz => (Finset.mem_erase.mp (ha hz)).2⟩
      · exact ⟨he, ha⟩
    · rintro ⟨he, ha⟩
      by_cases hv : v ∈ e
      · exact Or.inr ⟨he, hv, ha⟩
      · exact Or.inl ⟨he, fun z hz =>
          Finset.mem_erase.mpr ⟨fun heq => hv (heq ▸ hz), ha hz⟩⟩
  have prune (A : Finset V) : ∃ U ⊆ A, (∀ t ∈ T, ¬ t ⊆ U) ∧
      (∀ v ∈ U, (hit E U v).card ≤ D) ∧
      (D + 1) * A.card ≤ (D + 1) * U.card + cost A := by
    induction A using Finset.strongInductionOn
    rename_i A ih
    by_cases good : (∀ t ∈ T, ¬ t ⊆ A) ∧ (∀ v ∈ A, (hit E A v).card ≤ D)
    · exact ⟨A, Finset.Subset.rfl, good.1, good.2, by omega⟩
    have step : ∃ v ∈ A, D + 1 ≤ (hit E A v).card + (D + 1) * (hit T A v).card := by
      by_cases ht : ∀ t ∈ T, ¬ t ⊆ A
      · have hn : ¬ (∀ v ∈ A, (hit E A v).card ≤ D) := fun h => good ⟨ht, h⟩
        push_neg at hn
        obtain ⟨v, hv, hdeg⟩ := hn
        exact ⟨v, hv, by omega⟩
      · push_neg at ht
        obtain ⟨t, ht, hta⟩ := ht
        have hp : 0 < t.card := by rw [hT t ht]; decide
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hp
        have h1 : 1 ≤ (hit T A v).card :=
          Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hv, hta⟩⟩
        have hpay := Nat.mul_le_mul_left (D + 1) h1
        rw [Nat.mul_one] at hpay
        exact ⟨v, hta hv, by omega⟩
    obtain ⟨v, hv, hpay⟩ := step
    have hcost : cost (A.erase v) + (D + 1) ≤ cost A := by
      calc
        _ ≤ cost (A.erase v) + ((hit E A v).card + (D + 1) * (hit T A v).card) :=
          Nat.add_le_add_left hpay _
        _ = cost A := by
          dsimp only [cost]
          rw [← splitCost E A v, ← splitCost T A v, Nat.mul_add]
          omega
    obtain ⟨U, hu, ht, hdeg, hbound⟩ := ih (A.erase v) (Finset.erase_ssubset hv)
    refine ⟨U, fun z hz => (Finset.mem_erase.mp (hu hz)).2, ht, hdeg, ?_⟩
    have hc := Finset.card_erase_add_one hv
    calc
      (D + 1) * A.card = (D + 1) * (A.erase v).card + (D + 1) := by
        rw [← hc, Nat.mul_add, Nat.mul_one]
      _ ≤ ((D + 1) * U.card + cost (A.erase v)) + (D + 1) := Nat.add_le_add_right hbound _
      _ ≤ _ := by omega
  have hc : sample.card = (Fintype.card V).choose s := by simp [sample]
  have hne : sample.Nonempty := Finset.card_pos.mp (by rw [hc]; exact Nat.choose_pos hs)
  obtain ⟨A, ha, hmin⟩ := sample.exists_min_image cost hne
  have hac : A.card = s := (Finset.mem_powersetCard.mp ha).2
  have hcost : sample.card * cost A ≤ E.card * (Fintype.card V - 2).choose (s - 2) +
      (D + 1) * (T.card * (Fintype.card V - 3).choose (s - 3)) := by
    calc
      _ = ∑ _B ∈ sample, cost A := by simp [nsmul_eq_mul]
      _ ≤ ∑ B ∈ sample, cost B := Finset.sum_le_sum fun B hB => hmin B hB
      _ = (∑ B ∈ sample, (inside E B).card) + (D + 1) * ∑ B ∈ sample, (inside T B).card := by
        simp only [cost, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := Nat.add_le_add (incidences E 2 hE) (Nat.mul_le_mul_left _ (incidences T 3 hT))
  obtain ⟨U, hU, ht, hdeg, hp⟩ := prune A
  refine ⟨U, hac ▸ Finset.card_le_card hU, ht, hdeg, ?_⟩
  have h := Nat.mul_le_mul_left sample.card hp
  rw [Nat.mul_add, hc, hac] at h
  rw [hc] at hcost
  omega



end Problem

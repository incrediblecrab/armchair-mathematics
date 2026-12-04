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

section
open Classical
open scoped BigOperators

/-- At a marked link `A ⊆ N(u)`, predict the blockers outside `N(x)` by
an arbitrary list `Q`. For each predicted trace, tilt the count of its
extensions by `z` per shared blocker. The sum of the `m`th powers of
these counts costs at most the number of independent sets with a listed
trace. The list need not contain all traces, and `x` need not be in `A`. -/
theorem common_blocker_trace_contraction {V : Type} [Fintype V]
    (G : SimpleGraph V) (hf : G.CliqueFree 4) {u x : V} (hux : G.Adj u x)
    (A : Finset V) (hA : ∀ a ∈ A, G.Adj u a) (Q : Finset V → Prop)
    (m : ℕ) {z : ℝ} (hz : 0 ≤ z) (hm : (1 + z)^m ≤ 2) :
    let C := A.filter (G.Adj x)
    let stable : Finset V → Prop := fun S => ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b
    let F := A.powerset.filter (fun I => stable I ∧ Q (I \ C))
    ∑ T ∈ F.image (fun I => I \ C),
      (∑ I ∈ F.filter (fun I => I \ C = T), z^(I ∩ C).card)^m ≤ (F.card : ℝ) := by
  classical
  intro C stable F
  have neAdj {a b : V} (h : G.Adj a b) : a ≠ b := by
    rintro rfl
    simp at h
  have hC : stable C := by
    intro a ha b hb hab
    obtain ⟨haA, hxa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA, hxb⟩ := Finset.mem_filter.mp hb
    have hua := hA a haA
    have hub := hA b hbA
    apply hf ({u, x, a, b} : Finset V)
    constructor
    · intro v hv w hw hvw
      change v ∈ ({u, x, a, b} : Finset V) at hv
      change w ∈ ({u, x, a, b} : Finset V) at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
      rcases hv with h | h | h | h <;> subst v <;>
        rcases hw with h | h | h | h <;> subst w <;>
        first | exact (hvw rfl).elim | assumption | exact SimpleGraph.Adj.symm (by assumption)
    · simp [neAdj hux, neAdj hua, neAdj hub, neAdj hxa, neAdj hxb, neAdj hab]
  have evalSub (U : Finset V) :
      ∑ J ∈ U.powerset, z^J.card = (1 + z)^U.card := by
    first
    | simpa [add_comm] using
        (Finset.prod_one_add (s := U) (f := fun _ : V => z)).symm
    | simpa [add_comm] using (Finset.prod_one_add (fun _ : V => z) U).symm
    | simpa [add_comm] using (Finset.prod_one_add U (fun _ : V => z)).symm
    | induction U using Finset.induction_on with
      | empty => simp
      | @insert a U ha ih =>
        have hout {J : Finset V} (hJ : J ∈ U.powerset) : a ∉ J :=
          fun h => ha (Finset.mem_powerset.mp hJ h)
        have hd : Disjoint U.powerset (U.powerset.image (insert a)) := by
          apply Finset.disjoint_left.mpr
          intro J hJ hj
          obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hj
          exact hout hJ (Finset.mem_insert_self _ _)
        have he : (insert a U).powerset =
            U.powerset ∪ U.powerset.image (insert a) := by
          ext J
          constructor
          · intro hJ
            have hs := Finset.mem_powerset.mp hJ
            by_cases h : a ∈ J
            · apply Finset.mem_union_right
              refine Finset.mem_image.mpr ⟨J.erase a, Finset.mem_powerset.mpr ?_,
                Finset.insert_erase h⟩
              intro b hb
              exact (Finset.mem_insert.mp (hs (Finset.mem_erase.mp hb).2)).resolve_left
                (Finset.mem_erase.mp hb).1
            · apply Finset.mem_union_left
              apply Finset.mem_powerset.mpr
              intro b hb
              exact (Finset.mem_insert.mp (hs hb)).resolve_left (fun e => h (e ▸ hb))
          · intro hJ
            rcases Finset.mem_union.mp hJ with hJ | hJ
            · exact Finset.mem_powerset.mpr
                ((Finset.mem_powerset.mp hJ).trans (Finset.subset_insert _ _))
            · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hJ
              exact Finset.mem_powerset.mpr (Finset.insert_subset_insert _ (Finset.mem_powerset.mp hB))
        rw [he, Finset.sum_union hd, Finset.sum_image]
        · have hs : ∑ J ∈ U.powerset, z^(insert a J).card =
                (∑ J ∈ U.powerset, z^J.card) * z := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun J hJ => by rw [Finset.card_insert_of_notMem (hout hJ), pow_succ]
          rw [hs, ih, Finset.card_insert_of_notMem ha, pow_succ]
          ring
        · intro J hJ B hB e
          simpa [hout hJ, hout hB] using congrArg (fun D : Finset V => D.erase a) e
  let roots := F.image (fun I => I \ C)
  let fiber := fun T : Finset V => F.filter (fun I => I \ C = T)
  have localBound (T : Finset V) (hT : T ∈ roots) :
      (∑ I ∈ fiber T, z^(I ∩ C).card)^m ≤ ((fiber T).card : ℝ) := by
    obtain ⟨I₀, h₀, e₀⟩ := Finset.mem_image.mp hT
    obtain ⟨h₀A, h₀s, h₀Q⟩ := Finset.mem_filter.mp h₀
    have ht {a : V} (h : a ∈ T) : a ∈ I₀ ∧ a ∉ C := by
      rw [← e₀] at h
      exact Finset.mem_sdiff.mp h
    let U := C.filter (fun a => ∀ b ∈ T, ¬ G.Adj a b)
    have hu {a : V} (h : a ∈ U) : a ∈ C ∧ ∀ b ∈ T, ¬ G.Adj a b :=
      Finset.mem_filter.mp h
    have parts {J : Finset V} (hJ : J ⊆ U) :
        (T ∪ J) \ C = T ∧ (T ∪ J) ∩ C = J := by
      constructor
      · ext a
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun h => h.1.elim id (fun hj => (h.2 (hu (hJ hj)).1).elim),
          fun h => ⟨Or.inl h, (ht h).2⟩⟩
      · ext a
        simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun h => h.1.elim (fun h' => ((ht h').2 h.2).elim) id,
          fun h => ⟨Or.inr h, (hu (hJ h)).1⟩⟩
    have img : fiber T = U.powerset.image (fun J => T ∪ J) := by
      ext I
      constructor
      · intro hi
        obtain ⟨hiF, he⟩ := Finset.mem_filter.mp hi
        obtain ⟨_, his, _⟩ := Finset.mem_filter.mp hiF
        refine Finset.mem_image.mpr ⟨I ∩ C, Finset.mem_powerset.mpr ?_, ?_⟩
        · intro a ha
          obtain ⟨hai, hac⟩ := Finset.mem_inter.mp ha
          apply Finset.mem_filter.mpr
          refine ⟨hac, fun b hb => his a hai b ?_⟩
          rw [← he] at hb
          exact (Finset.mem_sdiff.mp hb).1
        · rw [← he]
          ext a
          by_cases h : a ∈ C <;> simp [h]
      · intro hi
        obtain ⟨J, hJU, rfl⟩ := Finset.mem_image.mp hi
        have hJ := Finset.mem_powerset.mp hJU
        have e := (parts hJ).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
          ?_, by rwa [e, ← e₀]⟩, e⟩
        · intro a ha
          rcases Finset.mem_union.mp ha with h | h
          · exact Finset.mem_powerset.mp h₀A (ht h).1
          · exact (Finset.mem_filter.mp (hu (hJ h)).1).1
        · intro a ha b hb
          rcases Finset.mem_union.mp ha with ha | ha <;>
            rcases Finset.mem_union.mp hb with hb | hb
          · exact h₀s a (ht ha).1 b (ht hb).1
          · exact fun h => (hu (hJ hb)).2 a ha h.symm
          · exact (hu (hJ ha)).2 b hb
          · exact hC a (hu (hJ ha)).1 b (hu (hJ hb)).1
    have inj {J B : Finset V} (hJ : J ∈ U.powerset) (hB : B ∈ U.powerset)
        (e : T ∪ J = T ∪ B) : J = B := by
      simpa only [(parts (Finset.mem_powerset.mp hJ)).2, (parts (Finset.mem_powerset.mp hB)).2]
        using congrArg (fun S : Finset V => S ∩ C) e
    have hw : ∑ I ∈ fiber T, z^(I ∩ C).card = (1 + z)^U.card := by
      rw [img, Finset.sum_image]
      · rw [← evalSub]
        exact Finset.sum_congr rfl fun J hJ => by rw [(parts (Finset.mem_powerset.mp hJ)).2]
      · intro J hJ B hB e
        exact inj hJ hB e
    have hc : (fiber T).card = 2^U.card := by
      rw [img, Finset.card_image_of_injOn, Finset.card_powerset]
      intro J hJ B hB e
      exact inj hJ hB e
    rw [hw, hc, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ = ((1 + z)^m)^U.card := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hm _
  change (∑ T ∈ roots, (∑ I ∈ fiber T, z^(I ∩ C).card)^m) ≤ _
  calc
    _ ≤ ∑ T ∈ roots, ((fiber T).card : ℝ) := Finset.sum_le_sum localBound
    _ = _ := by
      have count (T : Finset V) :
          ((fiber T).card : ℝ) = ∑ I ∈ F, if I \ C = T then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter]
        simp [fiber]
      simp_rw [count]
      rw [Finset.sum_comm]
      calc
        _ = ∑ _I ∈ F, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro I hi
          have h : I \ C ∈ roots := Finset.mem_image_of_mem _ hi
          simp [h]
        _ = _ := by simp

end



end Problem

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

/-- Exact blocker-count profile on an oriented edge. On the left, all `j` occupied
neighbors of `u` are also neighbors of `x`. Removing them leaves `T`; inserting
`u` into `T` then gives an independent set containing `u`. The predicate `Q`
can retain both the total size of `T` and the number of remaining blockers of `x`.
On the reverse switch, *every* choice of `j` available common neighbors works. -/
theorem exposed_edge_blocker_profile {V : Type} [Fintype V] (G : SimpleGraph V)
    (hf : G.CliqueFree 4) {u x : V} (hux : G.Adj u x)
    (j : ℕ) (Q : Finset V → Prop) :
    let N : V → Finset V := fun v => Finset.univ.filter (G.Adj v)
    let stable : Finset V → Prop := fun S => ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b
    let outside := (Finset.univ.erase u) \ N u
    let avail := fun T : Finset V =>
      (N u ∩ N x).filter (fun a => ∀ b ∈ T, ¬ G.Adj a b)
    ((Finset.univ : Finset (Finset V)).filter (fun I =>
      stable I ∧ u ∉ I ∧ I ∩ N u ⊆ N x ∧ (I ∩ N u).card = j ∧ Q (I \ N u))).card =
      ∑ T ∈ outside.powerset.filter (fun T => stable T ∧ Q T),
        (avail T).card.choose j := by
  classical
  intro N stable outside avail
  have hN {a b : V} : b ∈ N a ↔ G.Adj a b := by simp [N]
  have neAdj {a b : V} (h : G.Adj a b) : a ≠ b := by
    rintro rfl
    simpa using h
  have rev {a b : V} (h : G.Adj a b) : G.Adj b a := by
    first | exact h.symm | exact G.symm h | exact G.adj_symm h
  have common : stable (N u ∩ N x) := by
    intro a ha b hb hab
    have hua := hN.mp (Finset.mem_inter.mp ha).1
    have hxa := hN.mp (Finset.mem_inter.mp ha).2
    have hub := hN.mp (Finset.mem_inter.mp hb).1
    have hxb := hN.mp (Finset.mem_inter.mp hb).2
    apply hf ({u, x, a, b} : Finset V)
    constructor
    · intro v hv w hw hvw
      change v ∈ ({u, x, a, b} : Finset V) at hv
      change w ∈ ({u, x, a, b} : Finset V) at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
      rcases hv with h | h | h | h <;> subst v <;>
        rcases hw with h | h | h | h <;> subst w <;>
        first | exact (hvw rfl).elim | assumption | exact rev (by assumption)
    · simp [neAdj hux, neAdj hua, neAdj hub, neAdj hxa, neAdj hxb, neAdj hab]
  have recover (I : Finset V) : (I \ N u) ∪ (I ∩ N u) = I := by
    ext a
    by_cases ha : a ∈ N u <;> simp [ha]
  have splitParts {T S : Finset V} (hT : T ⊆ outside) (hS : S ⊆ avail T) :
      (T ∪ S) \ N u = T ∧ (T ∪ S) ∩ N u = S := by
    have ht {a : V} (ha : a ∈ T) : a ∉ N u := (Finset.mem_sdiff.mp (hT ha)).2
    have hs {a : V} (ha : a ∈ S) : a ∈ N u :=
      (Finset.mem_inter.mp (Finset.mem_filter.mp (hS ha)).1).1
    constructor
    · ext a
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun h => h.1.elim id (fun ha => (h.2 (hs ha)).elim),
        fun ha => ⟨Or.inl ha, ht ha⟩⟩
    · ext a
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun h => h.1.elim (fun ha => (ht ha h.2).elim) id,
        fun ha => ⟨Or.inr ha, hs ha⟩⟩
  let src := (Finset.univ : Finset (Finset V)).filter (fun I =>
    stable I ∧ u ∉ I ∧ I ∩ N u ⊆ N x ∧ (I ∩ N u).card = j ∧ Q (I \ N u))
  let roots := outside.powerset.filter (fun T => stable T ∧ Q T)
  let dst : Finset (Σ _ : Finset V, Finset V) :=
    roots.sigma (fun T => (avail T).powersetCard j)
  have hc : dst.card = ∑ T ∈ roots, (avail T).card.choose j := by
    simp only [dst, Finset.card_sigma, Finset.card_powersetCard]
  change src.card = ∑ T ∈ roots, (avail T).card.choose j
  rw [← hc]
  let enc (I : Finset V) : Σ _ : Finset V, Finset V := ⟨I \ N u, I ∩ N u⟩
  apply Finset.card_bij (fun I _ => enc I)
  · intro I hi
    obtain ⟨hI, hu, hx, hj, hQ⟩ := (Finset.mem_filter.mp hi).2
    apply Finset.mem_sigma.mpr
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr ?_, ?_, hQ⟩
      · intro a ha
        obtain ⟨haI, han⟩ := Finset.mem_sdiff.mp ha
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
          ⟨fun e => hu (e ▸ haI), Finset.mem_univ a⟩, han⟩
      · intro a ha b hb
        exact hI a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1
    · apply Finset.mem_powersetCard.mpr
      refine ⟨?_, hj⟩
      intro a ha
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).2, hx ha⟩,
          fun b hb => hI a (Finset.mem_inter.mp ha).1 b (Finset.mem_sdiff.mp hb).1⟩
  · intro I _ J _ he
    have h₁ : I \ N u = J \ N u := congrArg Sigma.fst he
    have h₂ : I ∩ N u = J ∩ N u :=
      congrArg (fun p : Σ _ : Finset V, Finset V => p.2) he
    simpa only [recover] using congrArg₂ (fun A B : Finset V => A ∪ B) h₁ h₂
  · rintro ⟨T, S⟩ hTS
    obtain ⟨hT, hS⟩ := Finset.mem_sigma.mp hTS
    obtain ⟨hTo, hstab, hQ⟩ := Finset.mem_filter.mp hT
    have hOut := Finset.mem_powerset.mp hTo
    obtain ⟨hAv, hj⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨eT, eS⟩ := splitParts hOut hAv
    have hm {a : V} (ha : a ∈ S) :
        a ∈ N u ∩ N x ∧ ∀ b ∈ T, ¬ G.Adj a b := Finset.mem_filter.mp (hAv ha)
    refine ⟨T ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · constructor
      · intro a ha b hb
        rcases Finset.mem_union.mp ha with ha | ha <;>
          rcases Finset.mem_union.mp hb with hb | hb
        · exact hstab a ha b hb
        · exact fun h => (hm hb).2 a ha (rev h)
        · exact (hm ha).2 b hb
        · exact common a (hm ha).1 b (hm hb).1
      · rw [eS, eT]
        refine ⟨?_, fun _ ha => (Finset.mem_inter.mp (hm ha).1).2, hj, hQ⟩
        intro hu
        rcases Finset.mem_union.mp hu with ht | hs
        · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hOut ht)).1).1 rfl
        · exact neAdj (hN.mp (Finset.mem_inter.mp (hm hs).1).1) rfl
    · change (⟨(T ∪ S) \ N u, (T ∪ S) ∩ N u⟩ : Σ _ : Finset V, Finset V) = ⟨T, S⟩
      rw [eT, eS]

end



end Problem

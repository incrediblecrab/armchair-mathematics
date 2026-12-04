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

/-- Reserve `M` as distinct witnesses for the first independent batch `R`.
A second independent batch can be assigned injectively without reusing `M`.
Every assignment is an actual edge to a fresh blocker or to a vertex of `R`,
except for at most `|B| - |R|` slots, where `B` is the blocker union of `R`.
In particular, when the first batch is Hall-tight there are no exceptions. -/
theorem reserved_batch_blocker_matching
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (I R A : Finset V)
    (hi : G.IsIndepSet (I : Set V))
    (hm : ∀ J : Finset V, G.IsIndepSet (J : Set V) → J.card ≤ I.card)
    (hr : G.IsIndepSet (R : Set V)) (ha : G.IsIndepSet (A : Set V))
    (hir : Disjoint I R) (haIR : Disjoint A (I ∪ R)) :
    let B := R.biUnion (fun y => I.filter (G.Adj y))
    ∀ M ⊆ B, M.card = R.card →
      ∃ f : ↥A ↪ V, ∀ a,
        f a ∈ B \ M ∨
          (f a ∈ (I \ B) ∪ R ∧ G.Adj a.val (f a)) := by
  classical
  let B := R.biUnion (fun y => I.filter (G.Adj y))
  intro M hMB hsize
  let J := (I \ B) ∪ R
  let D := B \ M
  have hBI : B ⊆ I := by
    intro z hz
    obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp hy).1
  have hsep {x y : V} (hx : x ∈ I \ B) (hy : y ∈ R) : ¬ G.Adj x y := by
    intro h
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr
      ⟨y, hy, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, h.symm⟩⟩)
  have hj : G.IsIndepSet (J : Set V) := by
    intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact hi (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hne
    · exact hsep hx hy
    · exact fun h => hsep hy hx h.symm
    · exact hr hx hy hne
  have hJR : Disjoint (I \ B) R := Finset.disjoint_left.mpr
    (fun _ hx hy => Finset.disjoint_left.mp hir (Finset.mem_sdiff.mp hx).1 hy)
  have hJD : Disjoint J D := by
    apply Finset.disjoint_left.mpr
    intro z hz hd
    rcases Finset.mem_union.mp hz with hz | hz
    · exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_sdiff.mp hd).1
    · exact Finset.disjoint_left.mp hir (hBI (Finset.mem_sdiff.mp hd).1) hz
  have hcap : I.card = J.card + D.card := by
    change I.card = ((I \ B) ∪ R).card + (B \ M).card
    rw [Finset.card_union_of_disjoint hJR, Finset.card_sdiff_of_subset hBI,
      Finset.card_sdiff_of_subset hMB]
    have := Finset.card_le_card hBI
    have := Finset.card_le_card hMB
    omega
  have hJsub : J ⊆ I ∪ R := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hz).1
    · exact Finset.mem_union_right _ hz
  let inc : ↥A ↪ V := ⟨Subtype.val, fun _ _ h => Subtype.ext h⟩
  let N := fun a : ↥A => J.filter (G.Adj a.val)
  let L := fun a : ↥A => N a ∪ D
  have hall (S : Finset ↥A) : S.card ≤ (S.biUnion L).card := by
    rcases S.eq_empty_or_nonempty with hs | ⟨b, hb⟩
    · simp [hs]
    let W := S.map inc
    let C := S.biUnion N
    have hWA : W ⊆ A := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
      exact a.property
    have hCJ : C ⊆ J := by
      intro z hz
      obtain ⟨a, _, h⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_filter.mp h).1
    have hd : Disjoint W (J \ C) := Finset.disjoint_left.mpr
      (fun _ hx hy => Finset.disjoint_left.mp haIR (hWA hx)
        (hJsub (Finset.mem_sdiff.mp hy).1))
    have cross {x y : V} (hx : x ∈ W) (hy : y ∈ J \ C) : ¬ G.Adj x y := by
      obtain ⟨a, has, rfl⟩ := Finset.mem_map.mp hx
      intro h
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_biUnion.mpr
        ⟨a, has, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, h⟩⟩)
    have hnew : G.IsIndepSet ((W ∪ (J \ C) : Finset V) : Set V) := by
      intro x hx y hy hne
      rcases Finset.mem_union.mp hx with hx | hx <;>
        rcases Finset.mem_union.mp hy with hy | hy
      · exact ha (hWA hx) (hWA hy) hne
      · exact cross hx hy
      · exact fun h => cross hy hx h.symm
      · exact hj (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hne
    have hc := hm _ hnew
    rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hCJ] at hc
    have hw : W.card = S.card := by simp [W]
    have hle := Finset.card_le_card hCJ
    have hdef : S.card ≤ C.card + D.card := by omega
    have hCD : Disjoint C D := Finset.disjoint_left.mpr
      (fun _ hx hy => Finset.disjoint_left.mp hJD (hCJ hx) hy)
    have hsub : C ∪ D ⊆ S.biUnion L := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨a, has, hn⟩ := Finset.mem_biUnion.mp hz
        exact Finset.mem_biUnion.mpr ⟨a, has, Finset.mem_union_left _ hn⟩
      · exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_union_right _ hz⟩
    exact hdef.trans (by
      rw [← Finset.card_union_of_disjoint hCD]
      exact Finset.card_le_card hsub)
  obtain ⟨f, hf, hfL⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  refine ⟨⟨f, hf⟩, fun a => ?_⟩
  rcases Finset.mem_union.mp (hfL a) with hn | hd
  · exact Or.inr (Finset.mem_filter.mp hn)
  · exact Or.inl hd



end Problem

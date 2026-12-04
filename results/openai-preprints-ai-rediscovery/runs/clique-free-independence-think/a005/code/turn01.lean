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

/-- A lower bound on simultaneous survival in an independent block `B`.
For an exposed triangle-free link, take `A` to be the link minus a center
and `B` its neighbors. Marks disjoint from `B` can accept the center; those
in `good` can alternatively accept any subset of at least `t` live neighbors.
The cost of reconstructing a mark is at most `4^s`, independent of `B.card`. -/
theorem independent_block_joint_survival {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hBA : B ⊆ A) (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (k s t : ℕ) :
    let Ω := A.powerset.filter (fun K => ∀ x ∈ K, ∀ y ∈ K, ¬ G.Adj x y)
    let live := fun J : Finset V => B.filter (fun x => ∀ y ∈ J, ¬ G.Adj x y)
    let small := Ω.filter (fun K => K.card ≤ k ∧ (K ∩ B).card ≤ s)
    let base := Ω.filter (fun J => J.card ≤ k ∧ Disjoint J B)
    let good := base.filter (fun J => t ≤ (live J).card)
    small.card ≤ (Ω.filter (fun K => s < (K ∩ B).card)).card +
      2 ^ t * base.card + 2 ^ (2 * s) * good.card := by
  classical
  let Ω := A.powerset.filter (fun K => ∀ x ∈ K, ∀ y ∈ K, ¬ G.Adj x y)
  let live := fun J : Finset V => B.filter (fun x => ∀ y ∈ J, ¬ G.Adj x y)
  let small := Ω.filter (fun K => K.card ≤ k ∧ (K ∩ B).card ≤ s)
  let big := Ω.filter (fun K => s < (K ∩ B).card)
  let base := Ω.filter (fun J => J.card ≤ k ∧ Disjoint J B)
  let good := base.filter (fun J => t ≤ (live J).card)
  change small.card ≤ big.card + 2 ^ t * base.card + 2 ^ (2 * s) * good.card
  have memΩ {K : Finset V} :
      K ∈ Ω ↔ K ⊆ A ∧ ∀ x ∈ K, ∀ y ∈ K, ¬ G.Adj x y := by
    simp only [Ω, Finset.mem_filter, Finset.mem_powerset]
  have memLive {J : Finset V} {x : V} :
      x ∈ live J ↔ x ∈ B ∧ ∀ y ∈ J, ¬ G.Adj x y := by
    simp only [live, Finset.mem_filter]
  have outSub (K : Finset V) : K \ B ⊆ K := fun _ h => (Finset.mem_sdiff.mp h).1
  have traceSub {K : Finset V} (hk : K ∈ Ω) : K ∩ B ⊆ live (K \ B) := by
    intro x hx
    obtain ⟨hxK, hxB⟩ := Finset.mem_inter.mp hx
    exact memLive.mpr ⟨hxB, fun y hy => (memΩ.mp hk).2 x hxK y (outSub K hy)⟩
  let flip := fun K : Finset V => (K \ B) ∪ (live (K \ B) \ K)
  have outside (K : Finset V) : flip K \ B = K \ B := by
    ext x
    simp only [flip, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨ha | ha, hb⟩
      · exact ha
      · exact (hb (memLive.mp ha.1).1).elim
    · intro h
      exact ⟨Or.inl h, h.2⟩
  have flipAt (K : Finset V) (x : V) (hx : x ∈ B) :
      x ∈ flip K ↔ x ∈ live (K \ B) ∧ x ∉ K := by
    simp [flip, hx]
  have invol {K : Finset V} (hk : K ∈ Ω) : flip (flip K) = K := by
    ext x
    by_cases hx : x ∈ B
    · rw [flipAt (flip K) x hx, outside K, flipAt K x hx]
      by_cases h : x ∈ K
      · have hl := traceSub hk (Finset.mem_inter.mpr ⟨h, hx⟩)
        simp [h, hl]
      · simp [h]
    · have eqv (J : Finset V) : x ∈ flip J ↔ x ∈ J := by
        have h : x ∉ live (J \ B) := fun hh => hx (memLive.mp hh).1
        simp [flip, hx, h]
      exact (eqv (flip K)).trans (eqv K)
  have flipMem {K : Finset V} (hk : K ∈ Ω) : flip K ∈ Ω := by
    obtain ⟨ha, hi⟩ := memΩ.mp hk
    apply memΩ.mpr
    constructor
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact ha (outSub K hx)
      · exact hBA (memLive.mp (Finset.mem_sdiff.mp hx).1).1
    · intro x hx y hy
      rcases Finset.mem_union.mp hx with hx | hx <;>
        rcases Finset.mem_union.mp hy with hy | hy
      · exact hi x (outSub K hx) y (outSub K hy)
      · exact fun h => (memLive.mp (Finset.mem_sdiff.mp hy).1).2 x hx (G.symm h)
      · exact (memLive.mp (Finset.mem_sdiff.mp hx).1).2 y hy
      · exact hB x (memLive.mp (Finset.mem_sdiff.mp hx).1).1
          y (memLive.mp (Finset.mem_sdiff.mp hy).1).1
  let wide := small.filter (fun K => 2 * s < (live (K \ B)).card)
  have wideBound : wide.card ≤ big.card := by
    apply Finset.card_le_card_of_injOn flip
    · intro K hK
      obtain ⟨hs, hw⟩ := Finset.mem_filter.mp hK
      obtain ⟨hk, _, htrace⟩ := Finset.mem_filter.mp hs
      have hcov : live (K \ B) ⊆ (flip K ∩ B) ∪ (K ∩ B) := by
        intro x hx
        have hb := (memLive.mp hx).1
        by_cases h : x ∈ K
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨h, hb⟩))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr
            ⟨(flipAt K x hb).mpr ⟨hx, h⟩, hb⟩))
      have hc := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      exact Finset.mem_filter.mpr ⟨flipMem hk, by omega⟩
    · intro K hK J hJ he
      have hk : K ∈ Ω := (Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).1
      have hj : J ∈ Ω := (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).1
      exact (invol hk).symm.trans ((congrArg flip he).trans (invol hj))
  let box := fun J : Finset V => (live J).powerset.image (fun L => J ∪ L)
  let packs := fun (U : Finset (Finset V)) (d : ℕ) =>
    (U.filter (fun J => (live J).card ≤ d)).biUnion box
  have packBound (U : Finset (Finset V)) (d : ℕ) :
      (packs U d).card ≤ 2 ^ d * U.card := by
    let U' := U.filter (fun J => (live J).card ≤ d)
    change (U'.biUnion box).card ≤ _
    calc
      _ ≤ ∑ J ∈ U', (box J).card := by apply Finset.card_biUnion_le
      _ ≤ ∑ _J ∈ U', 2 ^ d := by
        apply Finset.sum_le_sum
        intro J hJ
        have hd : (live J).card ≤ d := (Finset.mem_filter.mp hJ).2
        calc
          (box J).card ≤ (live J).powerset.card := by apply Finset.card_image_le
          _ = 2 ^ (live J).card := Finset.card_powerset _
          _ ≤ 2 ^ d := by gcongr
      _ = 2 ^ d * U'.card := by simp [Nat.mul_comm]
      _ ≤ 2 ^ d * U.card := Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
  have cover : small ⊆ (wide ∪ packs base t) ∪ packs good (2 * s) := by
    intro K hK
    obtain ⟨hk, hsize, _⟩ := Finset.mem_filter.mp hK
    let J := K \ B
    have hj : J ∈ base := by
      apply Finset.mem_filter.mpr
      refine ⟨memΩ.mpr ⟨fun _ h => (memΩ.mp hk).1 (outSub K h),
        fun x hx y hy => (memΩ.mp hk).2 x (outSub K hx) y (outSub K hy)⟩,
        (Finset.card_le_card (outSub K)).trans hsize, ?_⟩
      exact Finset.disjoint_left.mpr (fun _ hx => (Finset.mem_sdiff.mp hx).2)
    have hbox : K ∈ box J := by
      apply Finset.mem_image.mpr
      refine ⟨K ∩ B, Finset.mem_powerset.mpr (traceSub hk), ?_⟩
      ext x
      by_cases hx : x ∈ B <;> simp [J, hx]
    by_cases hw : 2 * s < (live J).card
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hK, hw⟩))))
    · by_cases ht : t ≤ (live J).card
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
          ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hj, ht⟩, by omega⟩, hbox⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
          (Finset.mem_biUnion.mpr ⟨J, Finset.mem_filter.mpr ⟨hj, by omega⟩, hbox⟩))))
  calc
    small.card ≤ _ := Finset.card_le_card cover
    _ ≤ (wide ∪ packs base t).card + (packs good (2 * s)).card := Finset.card_union_le _ _
    _ ≤ (wide.card + (packs base t).card) + (packs good (2 * s)).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add wideBound (packBound base t)) (packBound good _)



end Problem

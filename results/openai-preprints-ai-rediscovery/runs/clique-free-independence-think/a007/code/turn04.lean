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

/-- At least half the labelings meet twice the mean edge budget. Take `L i` to
be the ordered pairs of distinct points on common lines of direction `i`, and
`w` to be the adjacency indicator of the gadget. The resulting `good` can be
used in `line_template_overlay_selection`; no regularity of the gadget or
independence between different pairs on a line is needed. -/
theorem line_overlay_half_within_edge_budget
    {I V C : Type*} [Fintype I] [Fintype V] [Fintype C]
    (L : I → Finset (V × V)) (hL : ∀ i, ∀ p ∈ L i, p.1 ≠ p.2)
    (w : C → C → ℕ) :
    ∃ good : Finset (I → V → C),
      Fintype.card (I → V → C) ≤ 2 * good.card ∧
      ∀ f ∈ good,
        Fintype.card C ^ 2 * (∑ i : I, ∑ p ∈ L i, w (f i p.1) (f i p.2)) ≤
          2 * (∑ i : I, (L i).card) * (∑ a : C, ∑ b : C, w a b) := by
  classical
  let F := I → V → C
  let W := ∑ a : C, ∑ b : C, w a b
  let budget := (∑ i : I, (L i).card) * W
  let cost (f : F) :=
    Fintype.card C ^ 2 * (∑ i : I, ∑ p ∈ L i, w (f i p.1) (f i p.2))
  have hpair (i : I) (x y : V) (hxy : x ≠ y) :
      Fintype.card C ^ 2 * (∑ f : F, w (f i x) (f i y)) = Fintype.card F * W := by
    let patch (f : F) (z : C × C) : F :=
      Function.update f i (Function.update (Function.update (f i) x z.1) y z.2)
    have hpx (f : F) (z : C × C) : patch f z i x = z.1 := by
      simp [patch, Function.update, hxy]
    have hpy (f : F) (z : C × C) : patch f z i y = z.2 := by
      simp [patch]
    have hrestore (f : F) (z : C × C) : patch (patch f z) (f i x, f i y) = f := by
      funext j v
      by_cases hj : j = i
      · subst j
        by_cases hx : v = x
        · subst v
          exact hpx _ _
        · by_cases hy : v = y
          · subst v
            exact hpy _ _
          · simp [patch, Function.update, hx, hy]
      · simp [patch, Function.update, hj]
    let sw (p : F × (C × C)) : F × (C × C) :=
      (patch p.1 p.2, (p.1 i x, p.1 i y))
    have hinv : Function.Involutive sw := by
      rintro ⟨f, z⟩
      exact Prod.ext (hrestore f z) (Prod.ext (hpx f z) (hpy f z))
    let e : (F × (C × C)) ≃ (F × (C × C)) := ⟨sw, sw, hinv, hinv⟩
    let g (p : F × (C × C)) := w (p.1 i x) (p.1 i y)
    calc
      _ = ∑ p : F × (C × C), g p := by
        simp [g, Fintype.sum_prod_type, pow_two, Finset.mul_sum, Nat.mul_assoc]
      _ = ∑ p : F × (C × C), g (e p) := (Equiv.sum_comp e g).symm
      _ = ∑ _f : F, ∑ a : C, ∑ b : C, w a b := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro f _
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        change w (patch f (a,b) i x) (patch f (a,b) i y) = w a b
        rw [hpx, hpy]
      _ = _ := by simp [W]
  have hswap : (∑ f : F, ∑ i : I, ∑ p ∈ L i, w (f i p.1) (f i p.2)) =
      ∑ i : I, ∑ p ∈ L i, ∑ f : F, w (f i p.1) (f i p.2) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have htotal : (∑ f : F, cost f) = Fintype.card F * budget := by
    calc
      _ = Fintype.card C ^ 2 *
          (∑ f : F, ∑ i : I, ∑ p ∈ L i, w (f i p.1) (f i p.2)) := by
        simp only [cost, Finset.mul_sum]
      _ = ∑ i : I, ∑ p ∈ L i, Fintype.card C ^ 2 *
          (∑ f : F, w (f i p.1) (f i p.2)) := by
        rw [hswap]
        simp only [Finset.mul_sum]
      _ = ∑ i : I, ∑ _p ∈ L i, Fintype.card F * W :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p hp =>
          hpair i p.1 p.2 (hL i p hp)
      _ = ∑ i : I, (L i).card * (Fintype.card F * W) := by simp
      _ = (∑ i : I, (L i).card) * (Fintype.card F * W) := by rw [Finset.sum_mul]
      _ = _ := by dsimp only [budget]; ac_rfl
  let good := Finset.univ.filter fun f : F => cost f ≤ 2 * budget
  let bad := (Finset.univ : Finset F) \ good
  have hcards : bad.card + good.card = Fintype.card F := by
    dsimp only [bad]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ good), Finset.card_univ]
    exact Nat.sub_add_cancel (by simpa using Finset.card_le_card (Finset.subset_univ good))
  have hbad : bad.card * (2 * budget + 1) ≤ Fintype.card F * budget := calc
    _ = ∑ _f ∈ bad, 2 * budget + 1 := by simp
    _ ≤ ∑ f ∈ bad, cost f := by
      apply Finset.sum_le_sum
      intro f hf
      have hn : ¬ cost f ≤ 2 * budget := fun he =>
        (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      omega
    _ ≤ ∑ f : F, cost f := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := htotal
  refine ⟨good, ?_, ?_⟩
  · change Fintype.card F ≤ 2 * good.card
    by_contra! hn
    have hl : Fintype.card F ≤ 2 * bad.card := by omega
    have hp : 0 < bad.card := by omega
    have hm := Nat.mul_le_mul_right budget hl
    nlinarith only [hm, hbad, hp]
  · intro f hf
    have he : cost f ≤ 2 * budget := (Finset.mem_filter.mp hf).2
    simpa only [cost, budget, W, Nat.mul_assoc] using he



end Problem

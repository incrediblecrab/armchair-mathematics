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

-- from e05/library/l00
namespace Problem.IncidenceAxes

abbrev Layer (A F : Type*) := A × F × F

variable {A F : Type*} [Field F]

def Step (f : A → F) (i : F) (x y : Layer A F) : Prop :=
  y.2.1 - x.2.1 = i * (f y.1 - f x.1) ∧
  y.2.2 - x.2.2 = i^2 * (f y.1 - f x.1)

private theorem first_ne (f : A → F) (hf : Function.Injective f) {i : F}
    {x y : Layer A F} (h : Step f i x y) (hne : x ≠ y) :
    f y.1 - f x.1 ≠ 0 := by
  intro hzero
  have ha : y.1 = x.1 := hf (sub_eq_zero.mp hzero)
  have hb : y.2.1 = x.2.1 := sub_eq_zero.mp (by simpa only [hzero, mul_zero] using h.1)
  have hc : y.2.2 = x.2.2 := sub_eq_zero.mp (by simpa only [hzero, mul_zero] using h.2)
  exact hne (Prod.ext ha.symm (Prod.ext hb.symm hc.symm))

variable {f : A → F}

theorem triangle_axes (hf : Function.Injective f) {i j k : F} {x y z : Layer A F}
    (h : Step f i x y) (u : Step f j x z) (v : Step f k y z) (hne : x ≠ y) :
    i = j ∨ i = k := by
  have he : (i-j) * (i-k) * (f y.1 - f x.1) = 0 := by
    linear_combination -h.2 + (j+k)*h.1 + u.2 - (j+k)*u.1 - v.2 + (j+k)*v.1
  have he' := (mul_eq_zero.mp he).resolve_right (first_ne f hf h hne)
  exact (mul_eq_zero.mp he').imp sub_eq_zero.mp sub_eq_zero.mp

end Problem.IncidenceAxes

-- from e06/library/l00
namespace Problem.BernoulliDeletion

variable {V : Type*} [DecidableEq V]

noncomputable def sample : List V → (Finset V → ℝ) → Finset V → ℝ → ℝ
  | [], f, S, _ => f S
  | v :: L, f, S, p => p * sample L f S p + (1 - p) * sample L f (S.erase v) p

noncomputable def deletionSum : List V → (Finset V → ℝ) → Finset V → ℝ
  | [], _, _ => 0
  | v :: L, f, S => f S - f (S.erase v) + deletionSum L f S

private theorem sample_diff_add (L : List V) (f g : Finset V → ℝ) (v : V)
    (S : Finset V) (p : ℝ) :
    sample L (fun T => f T - f (T.erase v) + g T) S p =
      sample L f S p - sample L f (S.erase v) p + sample L g S p := by
  induction L generalizing S with
  | nil => rfl
  | cons u L ih =>
    have hc : (S.erase u).erase v = (S.erase v).erase u := by
      ext w
      simp only [Finset.mem_erase] <;> tauto
    simp only [sample, ih, hc] <;> ring

private theorem sample_hasDeriv (L : List V) (f : Finset V → ℝ) (S : Finset V) (p : ℝ) :
    ∃ a : ℝ, HasDerivAt (sample L f S) a p ∧ p * a = sample L (deletionSum L f) S p := by
  induction L generalizing S with
  | nil => exact ⟨0, hasDerivAt_const p (f S), by simp [sample, deletionSum]⟩
  | cons v L ih =>
    obtain ⟨a, ha, ea⟩ := ih S
    obtain ⟨b, hb, eb⟩ := ih (S.erase v)
    have hv : (S.erase v).erase v = S.erase v := by
      ext w
      simp only [Finset.mem_erase] <;> tauto
    refine ⟨_, ((hasDerivAt_id p).mul ha).add
      (((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).mul hb), ?_⟩
    change _ = p * sample L (fun T => f T - f (T.erase v) + deletionSum L f T) S p +
      (1 - p) * sample L (fun T => f T - f (T.erase v) + deletionSum L f T) (S.erase v) p
    rw [sample_diff_add L f (deletionSum L f) v S p,
      sample_diff_add L f (deletionSum L f) v (S.erase v) p, hv, ← ea, ← eb]
    try dsimp only [id, Pi.sub_apply]
    ring

theorem sample_derivative_identity (L : List V) (f : Finset V → ℝ) (S : Finset V) (p : ℝ) :
    p * deriv (sample L f S) p = sample L (deletionSum L f) S p := by
  obtain ⟨a, ha, he⟩ := sample_hasDeriv L f S p
  exact (congrArg (fun z : ℝ => p * z) ha.deriv).trans he

end Problem.BernoulliDeletion

private theorem jointBook_swap {A B : Type*} (X : Finset A) (Y : Finset B)
    (p : A → B → Prop) [∀ a b, Decidable (p a b)] :
    (∑ a ∈ X, (Y.filter (fun b => p a b)).card) =
      ∑ b ∈ Y, (X.filter (fun a => p a b)).card := by
  have count {C : Type*} (S : Finset C) (q : C → Prop) [DecidablePred q] :
      (S.filter q).card = ∑ c ∈ S, if q c then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [count]
  exact Finset.sum_comm

private theorem jointBook_subsets {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (B : Finset V) :
    (((Finset.univ : Finset V).powersetCard k).filter (fun T => T ⊆ B)) =
      B.powersetCard k := by
  ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  tauto

private theorem jointBook_extensions {V : Type*} [DecidableEq V]
    (B T : Finset V) (m : ℕ) :
    ((B.powersetCard m).filter (fun U => T ⊆ U)).card ≤
      B.card.choose (m - T.card) := by
  classical
  let S := (B.powersetCard m).filter (fun U => T ⊆ U)
  have hm : ∀ U ∈ S, U \ T ∈ B.powersetCard (m - T.card) := by
    intro U hU
    obtain ⟨hmU, htU⟩ := Finset.mem_filter.mp hU
    obtain ⟨hub, huc⟩ := Finset.mem_powersetCard.mp hmU
    exact Finset.mem_powersetCard.mpr
      ⟨fun _ hz => hub (Finset.mem_sdiff.mp hz).1, by
        rw [Finset.card_sdiff_of_subset htU, huc]⟩
  have hi : Set.InjOn (fun U : Finset V => U \ T) (↑S : Set (Finset V)) := by
    intro U hu W hw he
    have htu : T ⊆ U := (Finset.mem_filter.mp (show U ∈ S from hu)).2
    have htw : T ⊆ W := (Finset.mem_filter.mp (show W ∈ S from hw)).2
    change U \ T = W \ T at he
    ext x
    by_cases hx : x ∈ T
    · exact ⟨fun _ => htw hx, fun _ => htu hx⟩
    · simpa [Finset.mem_sdiff, hx] using (Finset.ext_iff.mp he x)
  simpa only [Finset.card_powersetCard, S] using
    (Finset.card_le_card_of_injOn (fun U : Finset V => U \ T) hm hi)

/-- Take `F` to be rich clique spines, `B e` a trimmed book of independent
pages of spine `e`, and `N x` the neighborhood of `x`. The extracted subbook
has simultaneous control of all its `t`-sets: their joint neighborhoods
contain more than `L` spines per vertex, not merely many common vertices. -/
theorem joint_book_extraction {V E : Type*} [Fintype V] [DecidableEq V]
    (X : Finset V) (F : Finset E) (N : V → Finset V) (B : E → Finset V)
    (b m t L : ℕ) (hb : ∀ e ∈ F, (B e).card = b)
    (hbudget : L * (∑ x ∈ X, ((N x).card).choose t) * b.choose (m - t) <
      F.card * b.choose m) :
    ∃ e ∈ F, ∃ U ⊆ B e, U.card = m ∧
      ∀ T ⊆ U, T.card = t →
        L * (X.filter (fun x => T ⊆ N x)).card <
          (F.filter (fun f => T ⊆ B f)).card := by
  classical
  let W := (Finset.univ : Finset V).powersetCard t
  let roots (T : Finset V) := (X.filter (fun x => T ⊆ N x)).card
  let spines (T : Finset V) := (F.filter (fun e => T ⊆ B e)).card
  let bad := W.filter (fun T => spines T ≤ L * roots T)
  let inside (e : E) := bad.filter (fun T => T ⊆ B e)
  have hroot : (∑ T ∈ W, roots T) = ∑ x ∈ X, ((N x).card).choose t := by
    calc
      _ = ∑ x ∈ X, (W.filter (fun T => T ⊆ N x)).card :=
        jointBook_swap W X (fun T x => T ⊆ N x)
      _ = _ := by simp only [W, jointBook_subsets, Finset.card_powersetCard]
  have hmass : (∑ T ∈ bad, spines T) ≤ L * ∑ x ∈ X, ((N x).card).choose t := by
    calc
      _ ≤ ∑ T ∈ bad, L * roots T :=
        Finset.sum_le_sum (fun T hT => (Finset.mem_filter.mp hT).2)
      _ = L * ∑ T ∈ bad, roots T := by rw [Finset.mul_sum]
      _ ≤ L * ∑ T ∈ W, roots T := by
        apply Nat.mul_le_mul_left
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intros
        exact Nat.zero_le _
      _ = _ := by rw [hroot]
  by_contra hn
  have hcost (e : E) (he : e ∈ F) :
      b.choose m ≤ (inside e).card * b.choose (m - t) := by
    let S := (B e).powersetCard m
    have hhit (U : Finset V) (hu : U ∈ S) :
        1 ≤ ((inside e).filter (fun T => T ⊆ U)).card := by
      apply Finset.card_pos.mpr
      by_contra hmiss
      apply hn
      obtain ⟨hub, huc⟩ := Finset.mem_powersetCard.mp hu
      refine ⟨e, he, U, hub, huc, ?_⟩
      intro T htu htc
      apply lt_of_not_ge
      intro hsmall
      have hbad : T ∈ bad := Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, htc⟩, hsmall⟩
      exact hmiss ⟨T, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hbad, htu.trans hub⟩, htu⟩⟩
    calc
      b.choose m = ∑ _U ∈ S, (1 : ℕ) := by simp [S, hb e he]
      _ ≤ ∑ U ∈ S, ((inside e).filter (fun T => T ⊆ U)).card := Finset.sum_le_sum hhit
      _ = ∑ T ∈ inside e, (S.filter (fun U => T ⊆ U)).card :=
        jointBook_swap S (inside e) (fun U T => T ⊆ U)
      _ ≤ ∑ _T ∈ inside e, b.choose (m - t) := by
        apply Finset.sum_le_sum
        intro T hT
        have hbad : T ∈ bad := (Finset.mem_filter.mp hT).1
        have hw : T ∈ W := (Finset.mem_filter.mp hbad).1
        have ht := (Finset.mem_powersetCard.mp hw).2
        simpa only [S, ht, hb e he] using jointBook_extensions (B e) T m
      _ = _ := by simp [nsmul_eq_mul]
  have hswap : (∑ e ∈ F, (inside e).card) = ∑ T ∈ bad, spines T :=
    jointBook_swap F bad (fun e T => T ⊆ B e)
  apply (not_lt_of_ge ?_) hbudget
  calc
    F.card * b.choose m = ∑ _e ∈ F, b.choose m := by simp [nsmul_eq_mul]
    _ ≤ ∑ e ∈ F, (inside e).card * b.choose (m - t) := Finset.sum_le_sum hcost
    _ = (∑ e ∈ F, (inside e).card) * b.choose (m - t) := by rw [Finset.sum_mul]
    _ ≤ _ := by rw [hswap]; exact Nat.mul_le_mul_right _ hmass



end Problem

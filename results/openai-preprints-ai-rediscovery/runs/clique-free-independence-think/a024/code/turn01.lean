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

open scoped BigOperators

/-- Exclusive filters can destroy cliques without inflating the edge budget.
Take `F` to consist of singletons, edges, and cliques of the order to be removed.
A filter on `B i` can, for example, select an independent subset of a link.
If every vertex has total retention `p`, an uncovered test set of size `k`
contributes exactly its independent-sampling weight `p^k`, while a test set
meeting any mask at least twice contributes zero. The weights may be signed. -/
open Classical in
theorem exclusive_filter_score
    {V L A : Type*} [DecidableEq V] [DecidableEq L] [Fintype A] [Nonempty A]
    (W : Finset V) (F : Finset (Finset V)) (J : Finset L)
    (B : L → Finset V) (T : L → A → Finset V)
    (μ : L → A → ℝ) (q : L → V → ℝ) (p : ℝ)
    (hW : ∀ s ∈ F, s ⊆ W)
    (hμ : ∀ i a, 0 ≤ μ i a) (htotal : ∀ i, ∑ a, μ i a = 1)
    (hmarg : ∀ i v, v ∈ B i →
      (∑ a, if v ∈ T i a then μ i a else 0) = q i v)
    (hskip : ∀ i v, v ∉ B i → q i v = 1)
    (hexcl : ∀ i a s, s ∈ F → s ∩ B i ⊆ T i a → (s ∩ B i).card ≤ 1)
    (hunif : ∀ v ∈ W, (∏ i ∈ J, q i v) = p)
    (w : Finset V → ℝ) :
    ∃ U ⊆ W, (∀ i ∈ J, ∃ a, U ∩ B i ⊆ T i a) ∧
      (∑ s ∈ F, w s * (if ∀ i ∈ J, (s ∩ B i).card ≤ 1 then p ^ s.card else 0)) ≤
        ∑ s ∈ F, if s ⊆ U then w s else 0 := by
  classical
  let fac (i : L) (s : Finset V) : ℝ :=
    if (s ∩ B i).card ≤ 1 then ∏ v ∈ s, q i v else 0
  have hfac (i : L) (s : Finset V) (hs : s ∈ F) :
      (∑ a, if s ∩ B i ⊆ T i a then μ i a else 0) = fac i s := by
    by_cases h : (s ∩ B i).card ≤ 1
    · simp only [fac, if_pos h]
      have hprod : (∏ v ∈ s ∩ B i, q i v) = ∏ v ∈ s, q i v :=
        Finset.prod_subset (fun _ hv => (Finset.mem_inter.mp hv).1)
          (fun v hvs hout => hskip i v (fun hv => hout (Finset.mem_inter.mpr ⟨hvs, hv⟩)))
      rw [← hprod]
      by_cases he : s ∩ B i = ∅
      · simpa [he] using htotal i
      · have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (show (s ∩ B i).card = 1 by omega)
        have hvB : v ∈ B i :=
          (Finset.mem_inter.mp (show v ∈ s ∩ B i by simp [hv])).2
        simpa [hv] using hmarg i v hvB
    · have hn (a : A) : ¬ s ∩ B i ⊆ T i a := fun ha => h (hexcl i a s hs ha)
      simp [fac, h, hn]
  have aux (I : Finset L) : ∀ b : Finset V → ℝ,
      ∃ U ⊆ W, (∀ i ∈ I, ∃ a, U ∩ B i ⊆ T i a) ∧
        (∑ s ∈ F, b s * ∏ i ∈ I, fac i s) ≤
          ∑ s ∈ F, if s ⊆ U then b s else 0 := by
    induction I using Finset.induction_on with
    | empty =>
      intro b
      refine ⟨W, fun _ hv => hv, by simp, ?_⟩
      simp only [Finset.prod_empty, mul_one]
      exact le_of_eq (Finset.sum_congr rfl fun s hs => (if_pos (hW s hs)).symm)
    | @insert i I hi ih =>
      intro b
      obtain ⟨U, hUW, hc, hb⟩ := ih (fun s => b s * fac i s)
      let R (a : A) := U.filter fun v => v ∉ B i ∨ v ∈ T i a
      have hRU (a : A) : R a ⊆ U := Finset.filter_subset _ _
      have hsub (a : A) (s : Finset V) :
          s ⊆ R a ↔ s ⊆ U ∧ s ∩ B i ⊆ T i a := by
        constructor
        · intro hz
          refine ⟨fun _ hv => hRU a (hz hv), ?_⟩
          intro v hv
          obtain ⟨hvs, hvB⟩ := Finset.mem_inter.mp hv
          exact ((Finset.mem_filter.mp (hz hvs)).2).resolve_left (fun hn => hn hvB)
        · rintro ⟨hu, ht⟩ v hv
          apply Finset.mem_filter.mpr
          refine ⟨hu hv, ?_⟩
          by_cases hvB : v ∈ B i
          · exact Or.inr (ht (Finset.mem_inter.mpr ⟨hv, hvB⟩))
          · exact Or.inl hvB
      let score (a : A) : ℝ := ∑ s ∈ F, if s ⊆ R a then b s else 0
      have havg : (∑ a, μ i a * score a) =
          ∑ s ∈ F, if s ⊆ U then b s * fac i s else 0 := by
        simp only [score, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s hs
        simp only [hsub]
        by_cases hu : s ⊆ U
        · simp only [hu, true_and, if_true]
          rw [← hfac i s hs, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          by_cases ht : s ∩ B i ⊆ T i a <;> simp [ht, mul_comm]
        · simp [hu]
      obtain ⟨a, _, ha⟩ :=
        Finset.exists_max_image (Finset.univ : Finset A) score Finset.univ_nonempty
      refine ⟨R a, fun _ hv => hUW (hRU a hv), ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with he | hj
        · subst j
          exact ⟨a, ((hsub a (R a)).mp (fun _ hv => hv)).2⟩
        · obtain ⟨z, hz⟩ := hc j hj
          exact ⟨z, fun _ hv => hz (Finset.mem_inter.mpr
            ⟨hRU a (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩)⟩
      · calc
          (∑ s ∈ F, b s * ∏ j ∈ insert i I, fac j s) =
              ∑ s ∈ F, (b s * fac i s) * ∏ j ∈ I, fac j s := by
                simp only [Finset.prod_insert hi, mul_assoc]
          _ ≤ _ := hb
          _ = ∑ z, μ i z * score z := havg.symm
          _ ≤ ∑ z, μ i z * score a := Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (ha z (Finset.mem_univ z)) (hμ i z)
          _ = score a := by rw [← Finset.sum_mul, htotal, one_mul]
  have hcollapse (s : Finset V) (hs : s ∈ F) :
      (∏ i ∈ J, fac i s) =
        (if ∀ i ∈ J, (s ∩ B i).card ≤ 1 then p ^ s.card else 0) := by
    by_cases hg : ∀ i ∈ J, (s ∩ B i).card ≤ 1
    · rw [if_pos hg]
      calc
        (∏ i ∈ J, fac i s) = ∏ i ∈ J, ∏ v ∈ s, q i v :=
          Finset.prod_congr rfl fun i hi => by simp [fac, hg i hi]
        _ = ∏ v ∈ s, ∏ i ∈ J, q i v := Finset.prod_comm
        _ = ∏ _v ∈ s, p := Finset.prod_congr rfl fun v hv => hunif v (hW s hs hv)
        _ = p ^ s.card := by simp
    · rw [if_neg hg]
      push_neg at hg
      obtain ⟨i, hi, hlt⟩ := hg
      exact Finset.prod_eq_zero hi (by simp [fac, not_le.mpr hlt])
  obtain ⟨U, hU, hc, hw⟩ := aux J w
  refine ⟨U, hU, hc, le_trans (le_of_eq ?_) hw⟩
  exact Finset.sum_congr rfl fun s hs => congrArg (w s * ·) (hcollapse s hs).symm



end Problem

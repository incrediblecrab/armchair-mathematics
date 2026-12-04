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

theorem weighted_family_entropy
    {V : Type*} [DecidableEq V] (W : Finset V) (F : Finset (Finset V))
    (hFW : F ⊆ W.powerset) (hF : F.Nonempty)
    (t : V → ℝ) (ht : ∀ v ∈ W, 0 < t v) :
    (F.card : ℝ) * Real.log (F.card : ℝ) ≤
      (F.card : ℝ) * (∑ v ∈ W, t v) +
        ∑ S ∈ F, ∑ v ∈ S, -Real.log (t v) := by
  classical
  have hZ : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  let m := ∑ v ∈ W, t v
  let b (S : Finset V) := ∑ v ∈ S, Real.log (t v)
  have hprod (S : Finset V) : S ⊆ W →
      (∏ v ∈ S, (t v + 1)) ≤ ∏ v ∈ S, Real.exp (t v) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      intro hsub
      have hSW : S ⊆ W := fun _ hv => hsub (Finset.mem_insert_of_mem hv)
      simp only [Finset.prod_insert ha]
      exact mul_le_mul (Real.add_one_le_exp _) (ih hSW)
        (Finset.prod_nonneg fun v hv => add_nonneg (ht v (hSW hv)).le zero_le_one)
        (Real.exp_pos _).le
  have hpart : (∑ S ∈ F, Real.exp (b S)) ≤ Real.exp m := by
    calc
      _ = ∑ S ∈ F, ∏ v ∈ S, t v := by
        apply Finset.sum_congr rfl
        intro S hS
        simp only [b, Real.exp_sum]
        exact Finset.prod_congr rfl fun v hv =>
          Real.exp_log (ht v ((Finset.mem_powerset.mp (hFW hS)) hv))
      _ ≤ ∑ S ∈ W.powerset, ∏ v ∈ S, t v :=
        Finset.sum_le_sum_of_subset_of_nonneg hFW fun S hS _ =>
          Finset.prod_nonneg fun v hv => (ht v ((Finset.mem_powerset.mp hS) hv)).le
      _ = ∏ v ∈ W, (t v + 1) := by
        first
        | solve | simp [Finset.prod_add]
        | solve | simp [add_comm, Finset.prod_one_add]
        | symm; exact?
      _ ≤ ∏ v ∈ W, Real.exp (t v) := hprod W (fun _ hv => hv)
      _ = Real.exp m := by simp only [m, Real.exp_sum]
  have hlin :
      (∑ S ∈ F, (Real.log (F.card : ℝ) + b S - m + 1)) ≤ (F.card : ℝ) := by
    calc
      _ ≤ ∑ S ∈ F, Real.exp (Real.log (F.card : ℝ) + b S - m) :=
        Finset.sum_le_sum fun S _ => Real.add_one_le_exp _
      _ = ((F.card : ℝ) / Real.exp m) * ∑ S ∈ F, Real.exp (b S) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        rw [Real.exp_sub, Real.exp_add, Real.exp_log hZ]
        ring
      _ ≤ ((F.card : ℝ) / Real.exp m) * Real.exp m :=
        mul_le_mul_of_nonneg_left hpart (div_nonneg hZ.le (Real.exp_pos _).le)
      _ = _ := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, b, m] at hlin
  simp only [Finset.sum_neg_distrib]
  linarith

open Classical in
theorem fractional_witness_link_entropy
    {V A : Type*} [DecidableEq V] [Fintype A]
    (W : Finset V) (F : Finset (Finset V)) (hFW : F ⊆ W.powerset) (hF : F.Nonempty)
    (R : A → Finset V) (μ : A → ℝ) (q : V → ℝ)
    (hind : ∀ i, (R i).powerset ⊆ F)
    (hμ : ∀ i, 0 ≤ μ i) (htotal : ∑ i, μ i = 1)
    (hq : ∀ v ∈ W, 0 < q v)
    (hcover : ∀ v ∈ W, q v ≤ ∑ i, if v ∈ R i then μ i else 0) :
    (F.card : ℝ) * Real.log (F.card : ℝ) ≤
      2 * ∑ S ∈ F, ∑ v ∈ S, -Real.log ((Real.log 2 / 2) * q v) := by
  classical
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hRW (i : A) : R i ⊆ W := Finset.mem_powerset.mp
    (hFW (hind i (Finset.mem_powerset.mpr (fun _ hv => hv))))
  have hsize (i : A) : ((R i).card : ℝ) * Real.log 2 ≤ Real.log (F.card : ℝ) := by
    have hc := Finset.card_le_card (hind i)
    rw [Finset.card_powerset] at hc
    have hc' : (2 : ℝ) ^ (R i).card ≤ (F.card : ℝ) := by exact_mod_cast hc
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hc'
  have count (i : A) :
      (∑ v ∈ W, if v ∈ R i then μ i else 0) = ((R i).card : ℝ) * μ i := by
    have he : W.filter (fun v => v ∈ R i) = R i := by
      ext v
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hv => ⟨hRW i hv, hv⟩⟩
    rw [← Finset.sum_filter, he]
    simp
  have hQ : Real.log 2 * (∑ v ∈ W, q v) ≤ Real.log (F.card : ℝ) := by
    calc
      _ ≤ Real.log 2 * (∑ v ∈ W, ∑ i, if v ∈ R i then μ i else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcover) htwo.le
      _ = ∑ i, μ i * (((R i).card : ℝ) * Real.log 2) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [count]
        ring
      _ ≤ ∑ i, μ i * Real.log (F.card : ℝ) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsize i) (hμ i)
      _ = _ := by rw [← Finset.sum_mul, htotal, one_mul]
  have hb : (∑ v ∈ W, (Real.log 2 / 2) * q v) ≤ Real.log (F.card : ℝ) / 2 := by
    rw [← Finset.mul_sum]
    linarith
  have he := weighted_family_entropy W F hFW hF (fun v => (Real.log 2 / 2) * q v)
    (fun v hv => mul_pos (half_pos htwo) (hq v hv))
  have hz : 0 ≤ (F.card : ℝ) := by positivity
  linarith [mul_le_mul_of_nonneg_left hb hz]

open Classical in
theorem fractional_witness_root_budget
    {V A : Type*} [DecidableEq V] [Fintype A]
    (W : Finset V) (F : Finset (Finset V)) (hFW : F ⊆ W.powerset) (hF : F.Nonempty)
    (R : A → Finset V) (μ : A → ℝ) (q : V → ℝ)
    (hind : ∀ i, (R i).powerset ⊆ F)
    (hμ : ∀ i, 0 ≤ μ i) (htotal : ∑ i, μ i = 1)
    (hq : ∀ v ∈ W, 0 < q v)
    (hcover : ∀ v ∈ W, q v ≤ ∑ i, if v ∈ R i then μ i else 0)
    (D : ℝ) (hD : 0 < D) :
    (1 + (F.card : ℝ)) * Real.log D ≤
      D + 2 * ∑ S ∈ F, ∑ v ∈ S, -Real.log ((Real.log 2 / 2) * q v) := by
  have hz : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  have hhalf (x : ℝ) (hx : 0 < x) : Real.log x ≤ x / 2 := by
    have he := Real.log_le_sub_one_of_pos (half_pos hx)
    rw [Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0)] at he
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hu : Real.log D - Real.log (F.card : ℝ) ≤ (D / 2) / (F.card : ℝ) := by
    calc
      _ = Real.log (D / (F.card : ℝ)) := (Real.log_div hD.ne' hz.ne').symm
      _ ≤ (D / (F.card : ℝ)) / 2 := hhalf _ (div_pos hD hz)
      _ = _ := by ring
  have he := fractional_witness_link_entropy W F hFW hF R μ q hind hμ htotal hq hcover
  linarith only [he, (le_div_iff₀ hz).mp hu, hhalf D hD]



end Problem

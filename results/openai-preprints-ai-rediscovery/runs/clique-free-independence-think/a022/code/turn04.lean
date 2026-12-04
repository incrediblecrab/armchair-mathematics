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

namespace BlockerResidual

open scoped BigOperators

noncomputable def potential (d : ℝ) : ℝ :=
  Real.log (Real.exp 2 + d) / (Real.exp 2 + d)

noncomputable def price (d : ℝ) : ℝ :=
  (Real.log (Real.exp 2 + d) - 1) / (Real.exp 2 + d)^2

private theorem supporting_line {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) :
    potential s + price s * (s-d) ≤ potential d := by
  let x := Real.exp 2 + s
  let y := Real.exp 2 + d
  have hx : 0 < x := add_pos_of_pos_of_nonneg (Real.exp_pos _) hs
  have hy : 0 < y := add_pos_of_pos_of_nonneg (Real.exp_pos _) hd
  have lx : 2 ≤ Real.log x := calc
    (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right hs)
  have ly : 2 ≤ Real.log y := calc
    (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right hd)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hlog
  have hh : (Real.log x - Real.log y + 1)*y ≤ x :=
    (le_div_iff₀ hy).mp (by linarith)
  change Real.log x / x + (Real.log x - 1)/x^2 * (s-d) ≤ Real.log y / y
  rw [show s-d = x-y by dsimp [x,y]; ring]
  apply sub_nonneg.mp
  by_cases h : y ≤ x
  · have he :
        Real.log y / y - (Real.log x / x + (Real.log x - 1)/x^2 * (x-y)) =
          ((2*x-y)*((x-y)-y*(Real.log x-Real.log y)) +
            (Real.log y-2)*(x-y)^2)/(x^2*y) := by
        field_simp [hx.ne', hy.ne'] <;> ring
    rw [he]
    exact div_nonneg (add_nonneg
      (mul_nonneg (by linarith) (by nlinarith only [hh]))
      (mul_nonneg (sub_nonneg.mpr ly) (sq_nonneg _))) (by positivity)
  · have he :
        Real.log y / y - (Real.log x / x + (Real.log x - 1)/x^2 * (x-y)) =
          (x^2*((Real.log y-Real.log x-1)*y+x) +
            (y-x)^2*((Real.log x-1)*y-x))/(x^2*y^2) := by
        field_simp [hx.ne', hy.ne'] <;> ring
    rw [he]
    have hn : 0 ≤ (Real.log x-1)*y-x := by
      nlinarith only [lt_of_not_ge h, mul_nonneg (sub_nonneg.mpr lx) hy.le]
    exact div_nonneg (add_nonneg
      (mul_nonneg (sq_nonneg _) (by nlinarith only [hh]))
      (mul_nonneg (sq_nonneg _) hn)) (by positivity)

private def MA {L : Type} [DecidableEq L] (F : (L → ℝ) → ℝ) : Prop :=
  ∀ p i, F p = p i * F (Function.update p i 1) + (1-p i) * F (Function.update p i 0)

private theorem ma_add {L : Type} [DecidableEq L] {F H : (L → ℝ) → ℝ}
    (hf : MA F) (hh : MA H) : MA (fun p => F p + H p) := by
  intro p i
  dsimp only
  nlinarith only [hf p i, hh p i]

private theorem ma_scale {L : Type} [DecidableEq L] (a : ℝ) {F : (L → ℝ) → ℝ}
    (hf : MA F) : MA (fun p => a * F p) := by
  intro p i
  dsimp only
  rw [hf p i]
  ring

private theorem ma_sum {L A : Type} [DecidableEq L] (S : Finset A)
    (F : A → (L → ℝ) → ℝ) (hf : ∀ a, MA (F a)) :
    MA (fun p => ∑ a ∈ S, F a p) := by
  intro p i
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => hf a p i

private theorem ma_missing {L : Type} [DecidableEq L] (j : L) :
    MA (fun p => 1-p j) := by
  intro p i
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h] <;> ring

private theorem ma_prod {L : Type} [DecidableEq L] (S : Finset L) :
    MA (fun p => ∏ j ∈ S, p j) := by
  intro p i
  dsimp only
  have same (a : ℝ) (U : Finset L) (hu : i ∉ U) :
      (∏ j ∈ U, Function.update p i a j) = ∏ j ∈ U, p j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hn : j ≠ i := by rintro rfl; exact hu hj
    simp [Function.update_of_ne hn]
  by_cases hi : i ∈ S
  · have peel (f : L → ℝ) :
        (∏ j ∈ S, f j) = f i * ∏ j ∈ S.erase i, f j := calc
      _ = ∏ j ∈ insert i (S.erase i), f j := by rw [Finset.insert_erase hi]
      _ = _ := by rw [Finset.prod_insert (by simp)]
    rw [peel p, peel (Function.update p i 1), peel (Function.update p i 0),
      same 1 _ (by simp), same 0 _ (by simp)]
    simp
  · rw [same 1 S hi, same 0 S hi]
    ring

private theorem ma_round {L : Type} [Fintype L] [DecidableEq L]
    {F : (L → ℝ) → ℝ} (hF : MA F) (q : L → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    ∃ T : Finset L, F q ≤ F (fun i => if i ∈ T then 1 else 0) := by
  classical
  have aux (S : Finset L) : ∀ (p : L → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      (∀ i ∉ S, p i = 0 ∨ p i = 1) →
      ∃ T : Finset L, F p ≤ F (fun i => if i ∈ T then 1 else 0) := by
    induction S using Finset.induction_on with
    | empty =>
      intro p _ fixed
      let T := Finset.univ.filter (fun i => p i = 1)
      refine ⟨T, le_of_eq (congrArg F ?_)⟩
      funext i
      rcases fixed i (by simp) with hi | hi <;> simp [T, hi]
    | @insert i S hi ih =>
      intro p hp fixed
      have step (a : ℝ) (ha : a = 0 ∨ a = 1) (hh : F p ≤ F (Function.update p i a)) :
          ∃ T : Finset L, F p ≤ F (fun j => if j ∈ T then 1 else 0) := by
        have ha' : 0 ≤ a ∧ a ≤ 1 := by rcases ha with rfl | rfl <;> norm_num
        have hb (j : L) : 0 ≤ Function.update p i a j ∧ Function.update p i a j ≤ 1 := by
          by_cases h : j = i
          · simpa [h] using ha'
          · simpa [Function.update_of_ne h] using hp j
        have hf (j : L) (hj : j ∉ S) :
            Function.update p i a j = 0 ∨ Function.update p i a j = 1 := by
          by_cases h : j = i
          · simpa [h] using ha
          · simpa [Function.update_of_ne h] using fixed j (by simp [h,hj])
        obtain ⟨T,hT⟩ := ih (Function.update p i a) hb hf
        exact ⟨T,hh.trans hT⟩
      rcases le_total (F (Function.update p i 0)) (F (Function.update p i 1)) with h | h
      · apply step 1 (Or.inr rfl)
        nlinarith only [hF p i, mul_nonneg (sub_nonneg.mpr (hp i).2) (sub_nonneg.mpr h)]
      · apply step 0 (Or.inl rfl)
        nlinarith only [hF p i, mul_nonneg (hp i).1 (sub_nonneg.mpr h)]
  exact aux Finset.univ q hq (by simp)

private theorem bit_prod {L : Type} [DecidableEq L] (T S : Finset L) :
    (∏ i ∈ S, if i ∈ T then (1 : ℝ) else 0) = if S ⊆ T then 1 else 0 := by
  by_cases h : S ⊆ T
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun i hi => if_pos (h hi))
  · rw [if_neg h]
    obtain ⟨i,hi,ht⟩ : ∃ i ∈ S, i ∉ T := by
      by_contra! hh
      exact h (fun i hi => hh i hi)
    exact Finset.prod_eq_zero hi (if_neg ht)

/-- Take the labels to be independent centers, `C v` the labels whose selection
deletes `v`, and `w = 1`. Labels outside `T` are selected. Extra zero-weight
labels allow additional thinning. With `s = B/A` and `A > 0`, the certified
residual contribution simplifies to `k * A * potential (B/A)`. -/
theorem blocker_residual_certificate {V L : Type} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : V → Finset L) (q w : L → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (k s : ℝ) (hk : 0 ≤ k) (hs : 0 ≤ s) :
    let A := ∑ v : V, ∏ i ∈ C v, q i
    let B := ∑ v : V, ∑ u ∈ G.neighborFinset v, ∏ i ∈ C v ∪ C u, q i
    ∃ T : Finset L,
      let U := Finset.univ.filter (fun v => C v ⊆ T)
      (∑ i : L, w i * (1-q i)) +
        k * ((potential s + price s*s)*A - price s*B) ≤
        (∑ i ∈ Finset.univ \ T, w i) +
          k * ∑ v ∈ U, potential ((G.neighborFinset v ∩ U).card : ℝ) := by
  classical
  let mass := fun p : L → ℝ => ∑ v : V, ∏ i ∈ C v, p i
  let edges := fun p : L → ℝ => ∑ v : V, ∑ u ∈ G.neighborFinset v, ∏ i ∈ C v ∪ C u, p i
  let earn := fun p : L → ℝ => ∑ i : L, w i * (1-p i)
  let a := potential s + price s*s
  let F := fun p : L → ℝ => earn p + k*(a*mass p + (-price s)*edges p)
  have hm : MA mass := ma_sum _ _ (fun v => ma_prod (C v))
  have he : MA edges := ma_sum _ _ (fun v =>
    ma_sum (G.neighborFinset v) _ (fun u => ma_prod (C v ∪ C u)))
  have hw : MA earn := ma_sum _ _ (fun i => ma_scale (w i) (ma_missing i))
  have hF : MA F := ma_add hw (ma_scale k (ma_add (ma_scale a hm) (ma_scale (-price s) he)))
  obtain ⟨T,hT⟩ := ma_round hF q hq
  let bit := fun i : L => if i ∈ T then (1 : ℝ) else 0
  let U := Finset.univ.filter (fun v => C v ⊆ T)
  let d := fun v : V => ((G.neighborFinset v ∩ U).card : ℝ)
  have mT : mass bit = (U.card : ℝ) := calc
    _ = ∑ v : V, if C v ⊆ T then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl (fun v _ => bit_prod T (C v))
    _ = _ := by rw [← Finset.sum_filter]; simp [U]
  have hu (v u : V) : C v ∪ C u ⊆ T ↔ C v ⊆ T ∧ C u ⊆ T := by
    constructor
    · intro h
      exact ⟨fun _ hi => h (Finset.mem_union.mpr (Or.inl hi)),
        fun _ hi => h (Finset.mem_union.mpr (Or.inr hi))⟩
    · rintro ⟨hv,hw'⟩ i hi
      exact (Finset.mem_union.mp hi).elim (fun h => hv h) (fun h => hw' h)
  have row (v : V) :
      (∑ u ∈ G.neighborFinset v, ∏ i ∈ C v ∪ C u, bit i) =
        if C v ⊆ T then d v else 0 := by
    dsimp only [bit]
    simp_rw [bit_prod, hu]
    by_cases h : C v ⊆ T
    · simp only [h, true_and, if_true]
      have hset : (G.neighborFinset v).filter (fun u => C u ⊆ T) =
          G.neighborFinset v ∩ U := by ext u; simp [U]
      rw [← Finset.sum_filter, hset]
      simp [d]
    · simp [h]
  have eT : edges bit = ∑ v ∈ U, d v := calc
    _ = ∑ v : V, if C v ⊆ T then d v else 0 := Finset.sum_congr rfl (fun v _ => row v)
    _ = _ := by rw [← Finset.sum_filter]
  have wT : earn bit = ∑ i ∈ Finset.univ \ T, w i := by
    have ht : Finset.univ \ T = Finset.univ.filter (fun i => i ∉ T) := by ext i; simp
    rw [ht, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ T <;> simp [bit,hi]
  have point (v : V) : a + (-price s)*d v ≤ potential (d v) := by
    have hd : 0 ≤ d v := by dsimp [d]; positivity
    dsimp only [a]
    nlinarith only [supporting_line hs hd]
  have total : a*(U.card : ℝ) + (-price s)*(∑ v ∈ U, d v) ≤ ∑ v ∈ U, potential (d v) := by
    have ht := Finset.sum_le_sum (s := U) (fun v _ => point v)
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      mul_comm (U.card : ℝ) a] using ht
  refine ⟨T, ?_⟩
  change earn q + k*(a*mass q - price s*edges q) ≤
    (∑ i ∈ Finset.univ \ T, w i) + k*∑ v ∈ U, potential (d v)
  change earn q + k*(a*mass q + (-price s)*edges q) ≤
    earn bit + k*(a*mass bit + (-price s)*edges bit) at hT
  rw [mT,eT,wT] at hT
  linarith only [hT, mul_le_mul_of_nonneg_left total hk]

end BlockerResidual



end Problem

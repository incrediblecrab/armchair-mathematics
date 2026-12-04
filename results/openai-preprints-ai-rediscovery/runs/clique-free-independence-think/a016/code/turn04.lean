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

private theorem balanced_cut_collision_cost (a t : ℕ) (hta : t ≤ a) :
    (2*a).choose a ≤ 4^(if t ≤ 1 then 0 else t) *
      min ((2*a).choose a) (2 * (2*a-t).choose a) := by
  by_cases h : (2*a).choose a ≤ 2 * (2*a-t).choose a
  · rw [min_eq_left h]
    have hp : 1 ≤ (4 : ℕ)^(if t ≤ 1 then 0 else t) :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    simpa only [one_mul] using Nat.mul_le_mul_right ((2*a).choose a) hp
  rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
  by_cases ht : t ≤ 1
  · rw [if_pos ht, pow_zero, one_mul]
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.sub_zero] <;> omega
    · cases a with
      | zero => omega
      | succ b =>
        have hs := Nat.choose_symm (show b ≤ 2*b+1 by omega)
        rw [show 2*b+1-b = b+1 by omega] at hs
        have he : (2*(b+1)).choose (b+1) = 2 * (2*b+1).choose (b+1) := by
          rw [show 2*(b+1) = (2*b+1)+1 by omega, Nat.choose_succ_succ]
          omega
        simpa only [show 2*(b+1)-1 = 2*b+1 by omega] using he.le
  rw [if_neg ht]
  have grow (b u : ℕ) : ∀ j : ℕ, (2*b+u).choose j ≤ 2^u * (2*b).choose b := by
    induction u with
    | zero =>
      intro j
      have hm : (2*b).choose j ≤ (2*b).choose ((2*b)/2) := by
        first | exact Nat.choose_le_middle _ _ | exact?
      simpa [show 2*b/2 = b by omega] using hm
    | succ u ih =>
      intro j
      cases j with
      | zero =>
        have hh := ih 0
        simp only [Nat.choose_zero_right, pow_succ] at hh ⊢
        nlinarith
      | succ j =>
        rw [Nat.add_succ, Nat.choose_succ_succ, pow_succ]
        nlinarith [ih j, ih (j+1)]
  let b := a - t
  have hb : b+t = a := Nat.sub_add_cancel hta
  have hg := grow b (2*t) a
  rw [show 2*b+2*t = 2*a by omega, pow_mul] at hg
  have hl := Problem.overlay_choose_product (2*b) t b t
  rw [Nat.choose_self, Nat.mul_one, show 2*b+t = 2*a-t by omega, hb] at hl
  exact hg.trans (Nat.mul_le_mul_left (4^t) (by omega))

/-- Lower bound on the budget of the balanced block-cut witness. Each `T ∈ R`
can be pruned to a `k`-set without overfilling a half-block. Its collision load
charges nothing for singleton intersections and charges each vertex of every
larger intersection. If the bound below forces the budget to reach the total
number of cuts, the first-moment certificate cannot work on this host. -/
theorem balanced_block_cut_budget_floor {V I : Type} [DecidableEq V] [Fintype I]
    (F : I → Finset V) (a : I → ℕ) (hbal : ∀ i, (F i).card = 2 * a i)
    (W : Finset V) (R : Finset (Finset V)) (k m M : ℕ)
    (hR : ∀ T ∈ R, T ⊆ W ∧ T.card = m)
    (hprune : ∀ T ∈ R, k + (∑ i : I, ((F i ∩ T).card - a i)) ≤ T.card)
    (hload : ∀ T ∈ R,
      (∑ i : I, if (F i ∩ T).card ≤ 1 then 0 else (F i ∩ T).card) ≤ M) :
    R.card * (∏ i : I, (F i).card.choose (a i)) ≤
      4^M * ((W.card-k).choose (m-k) *
        ∑ S ∈ W.powersetCard k, ∏ i : I, min ((F i).card.choose (a i))
          (2 * (F i \ S).card.choose (a i))) := by
  classical
  let w (j : ℕ) := if j ≤ 1 then 0 else j
  have wm {u v : ℕ} (h : u ≤ v) : w u ≤ w v := by
    dsimp only [w]
    split_ifs <;> omega
  have monoI (A : Finset V) {X Y : Finset V} (h : X ⊆ Y) : A ∩ X ⊆ A ∩ Y := by
    intro v hv
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, h (Finset.mem_inter.mp hv).2⟩
  have prune (T : Finset V) (J : Finset I) :
      ∃ X ⊆ T, (∀ i ∈ J, (F i ∩ X).card ≤ a i) ∧
        T.card ≤ X.card + ∑ i ∈ J, ((F i ∩ T).card - a i) := by
    induction J using Finset.induction_on with
    | empty => exact ⟨T, fun _ h => h, by simp, by simp⟩
    | @insert i J hi ih =>
      obtain ⟨X, hXT, hcap, hsize⟩ := ih
      let E := F i ∩ X
      obtain ⟨D, hDE, hD⟩ : ∃ D ⊆ E, D.card = E.card - a i := by
        first
        | exact Finset.exists_subset_card_eq (Nat.sub_le _ _)
        | exact Finset.exists_subset_card_eq E (Nat.sub_le _ _)
      have hEX : E ⊆ X := fun _ h => (Finset.mem_inter.mp h).2
      have hDX : D ⊆ X := fun _ h => hEX (hDE h)
      have hrem : X \ D ⊆ X := fun _ h => (Finset.mem_sdiff.mp h).1
      refine ⟨X \ D, fun _ h => hXT (hrem h), ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · have he : F i ∩ (X \ D) = E \ D := by
            ext v
            simp only [E, Finset.mem_inter, Finset.mem_sdiff]
            tauto
          rw [he, Finset.card_sdiff_of_subset hDE, hD]
          omega
        · exact (Finset.card_le_card (monoI _ hrem)).trans (hcap j hj)
      · have hx := Finset.card_le_card hEX
        have ht : E.card ≤ (F i ∩ T).card := Finset.card_le_card (monoI _ hXT)
        rw [Finset.card_sdiff_of_subset hDX, hD, Finset.sum_insert hi]
        omega
  let C := W.powersetCard k
  let B := ∏ i : I, (F i).card.choose (a i)
  let cost (S : Finset V) (i : I) :=
    min ((F i).card.choose (a i)) (2 * (F i \ S).card.choose (a i))
  let f (S : Finset V) := ∏ i : I, cost S i
  have row (T : Finset V) (hT : T ∈ R) :
      B ≤ 4^M * ∑ S ∈ C, if S ⊆ T then f S else 0 := by
    obtain ⟨X, hXT, hcapX, hs⟩ := prune T Finset.univ
    have hp := hprune T hT
    have hk : k ≤ X.card := by omega
    obtain ⟨S, hSX, hSk⟩ : ∃ S ⊆ X, S.card = k := by
      first | exact Finset.exists_subset_card_eq hk | exact Finset.exists_subset_card_eq X hk
    have hST : S ⊆ T := fun _ h => hXT (hSX h)
    have hSC : S ∈ C := Finset.mem_powersetCard.mpr
      ⟨fun _ h => (hR T hT).1 (hST h), hSk⟩
    have each (i : I) :
        (F i).card.choose (a i) ≤ 4^(w (F i ∩ S).card) * cost S i := by
      have hc := (Finset.card_le_card (monoI (F i) hSX)).trans (hcapX i (Finset.mem_univ _))
      have he : F i \ S = F i \ (F i ∩ S) := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hd : (F i \ S).card = 2*a i - (F i ∩ S).card := by
        rw [he, Finset.card_sdiff_of_subset
          (show F i ∩ S ⊆ F i from fun _ h => (Finset.mem_inter.mp h).1), hbal i]
      simpa only [cost, w, hbal i, hd] using balanced_cut_collision_cost _ _ hc
    have hm : (∑ i : I, w (F i ∩ S).card) ≤ M :=
      (Finset.sum_le_sum fun i _ => wm (Finset.card_le_card (monoI (F i) hST))).trans
        (hload T hT)
    have hpow (J : Finset I) :
        (∏ i ∈ J, (4 : ℕ)^(w (F i ∩ S).card)) = 4^(∑ i ∈ J, w (F i ∩ S).card) := by
      induction J using Finset.induction_on with
      | empty => simp
      | @insert i J hi ih => simp only [Finset.prod_insert hi, Finset.sum_insert hi, pow_add, ih]
    have hsingle := Finset.single_le_sum (f := fun A => if A ⊆ T then f A else 0)
      (fun _ _ => Nat.zero_le _) hSC
    calc
      B ≤ ∏ i : I, (4^(w (F i ∩ S).card) * cost S i) :=
        Finset.prod_le_prod' fun i _ => each i
      _ = 4^(∑ i : I, w (F i ∩ S).card) * f S := by
        rw [Finset.prod_mul_distrib, hpow]
      _ ≤ 4^M * f S := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hm)
      _ ≤ _ := Nat.mul_le_mul_left _ (by simpa only [if_pos hST] using hsingle)
  have column (S : Finset V) (hS : S ∈ C) :
      (∑ T ∈ R, if S ⊆ T then f S else 0) ≤ (W.card-k).choose (m-k) * f S := by
    obtain ⟨hSW, hSk⟩ := Finset.mem_powersetCard.mp hS
    have lift : R.filter (fun T => S ⊆ T) ⊆
        ((W \ S).powersetCard (m-k)).image (fun D => S ∪ D) := by
      intro T hT
      obtain ⟨hTR, hST⟩ := Finset.mem_filter.mp hT
      refine Finset.mem_image.mpr ⟨T \ S, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro v hv
        exact Finset.mem_sdiff.mpr
          ⟨(hR T hTR).1 (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
      · rw [Finset.card_sdiff_of_subset hST, (hR T hTR).2, hSk]
      · ext v
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (h | ⟨h, _⟩)
          · exact hST h
          · exact h
        · intro h
          by_cases hv : v ∈ S
          · exact Or.inl hv
          · exact Or.inr ⟨h, hv⟩
    have hn := (Finset.card_le_card lift).trans Finset.card_image_le
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hSW, hSk] at hn
    rw [← Finset.sum_filter]
    simpa using Nat.mul_le_mul_right (f S) hn
  change R.card * B ≤ 4^M * ((W.card-k).choose (m-k) * ∑ S ∈ C, f S)
  calc
    R.card * B = ∑ _T ∈ R, B := by simp
    _ ≤ ∑ T ∈ R, 4^M * ∑ S ∈ C, if S ⊆ T then f S else 0 := Finset.sum_le_sum row
    _ = 4^M * ∑ S ∈ C, ∑ T ∈ R, if S ⊆ T then f S else 0 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4^M * ∑ S ∈ C, (W.card-k).choose (m-k) * f S :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum column)
    _ = _ := by rw [← Finset.mul_sum]



end Problem

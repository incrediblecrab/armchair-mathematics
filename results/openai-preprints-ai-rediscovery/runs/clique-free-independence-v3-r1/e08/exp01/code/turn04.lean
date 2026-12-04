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

namespace RectangleOverlay

open Classical
open scoped BigOperators

private theorem sum_over_fibers {E V R : Type*} [Fintype E] [Fintype V] [Semiring R]
    (p : E → V) (b : ℕ)
    (hb : ∀ x, (Finset.univ.filter (fun e => p e = x)).card = b) (f : V → R) :
    (∑ e : E, f (p e)) = (b : R) * ∑ x : V, f x := by
  classical
  calc
    _ = ∑ e : E, ∑ x : V, if p e = x then f x else 0 := by simp
    _ = ∑ x : V, ∑ e : E, if p e = x then f x else 0 := Finset.sum_comm
    _ = ∑ x : V, (b : R) * f x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter, Finset.sum_const, hb, nsmul_eq_mul]
    _ = _ := by rw [Finset.mul_sum]

noncomputable def commonCount {V : Type*} [Fintype V] (H : SimpleGraph V)
    (x y : V) : ℕ :=
  ∑ z : V, if H.Adj x z ∧ H.Adj y z then 1 else 0

noncomputable def fourWalks {V : Type*} [Fintype V] (H : SimpleGraph V) : ℝ :=
  ∑ t : V × V, (commonCount H t.1 t.2 : ℝ)^2

section Lift

variable {E V : Type*} [Fintype E] [Fintype V]
variable (p : E → V) (b : ℕ)
variable (hb : ∀ x, (Finset.univ.filter (fun e => p e = x)).card = b)
variable (H : SimpleGraph V) (K : SimpleGraph E)
variable (hk : ∀ e f, K.Adj e f ↔ H.Adj (p e) (p f))

include hb hk

theorem commonCount_lift (x y : E) :
    commonCount K x y = b * commonCount H (p x) (p y) := by
  classical
  calc
    _ = ∑ z : E, if H.Adj (p x) (p z) ∧ H.Adj (p y) (p z) then (1 : ℕ) else 0 := by
      unfold commonCount
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : H.Adj (p x) (p z) ∧ H.Adj (p y) (p z)
      · have h' := And.intro ((hk x z).mpr h.1) ((hk y z).mpr h.2)
        simp [h, h']
      · have h' : ¬ (K.Adj x z ∧ K.Adj y z) :=
          fun u => h ⟨(hk x z).mp u.1, (hk y z).mp u.2⟩
        simp [h, h']
    _ = _ := by
      simpa [commonCount] using sum_over_fibers p b hb
        (fun z => if H.Adj (p x) z ∧ H.Adj (p y) z then (1 : ℕ) else 0)

theorem fourWalks_lift : fourWalks K = (b : ℝ)^4 * fourWalks H := by
  classical
  let f : V → V → ℝ := fun x y => (commonCount H x y : ℝ)^2
  have hinner (x : V) :
      (∑ e : E, f x (p e)) = (b : ℝ) * ∑ y : V, f x y :=
    sum_over_fibers p b hb (f x)
  have houter := sum_over_fibers p b hb (fun x => ∑ y : V, f x y)
  simp only [fourWalks, Fintype.sum_prod_type]
  calc
    _ = ∑ e : E, ∑ g : E, (b : ℝ)^2 * f (p e) (p g) := by
      simp only [f, commonCount_lift p b hb H K hk, Nat.cast_mul, mul_pow]
    _ = (b : ℝ)^2 * ((b : ℝ) * ((b : ℝ) * ∑ x : V, ∑ y : V, f x y)) := by
      simp_rw [← Finset.mul_sum, hinner, ← Finset.mul_sum, houter]
    _ = _ := by dsimp only [f]; ring

theorem mixed_wedges_sq_le (S : Finset (E × E)) :
    (∑ t ∈ S, (commonCount K t.1 t.2 : ℝ))^2 ≤
      (S.card : ℝ) * ((b : ℝ)^4 * fourWalks H) := by
  classical
  let f : E × E → ℝ := fun t => commonCount K t.1 t.2
  calc
    _ ≤ (S.card : ℝ) * ∑ t ∈ S, (f t)^2 := by
      simpa [f] using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
    _ ≤ (S.card : ℝ) * fourWalks K := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun _ _ _ => sq_nonneg _)
    _ = _ := by rw [fourWalks_lift p b hb H K hk]

end Lift

section Regular

variable {X : Type*} [Fintype X] (G : SimpleGraph X) (D : ℕ)
variable (hD : ∀ z : X, (∑ x : X, if G.Adj x z then (1 : ℕ) else 0) = D)

include hD

theorem total_wedges :
    (∑ t : X × X, commonCount G t.1 t.2) = Fintype.card X * D^2 := by
  classical
  have h (z : X) :
      (∑ t : X × X, if G.Adj t.1 z ∧ G.Adj t.2 z then (1 : ℕ) else 0) = D^2 := by
    rw [Fintype.sum_prod_type, sq, ← hD z, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : G.Adj x z <;> simp [hx]
  unfold commonCount
  rw [Finset.sum_comm]
  simp [h, nsmul_eq_mul]

theorem mixed_wedges_family {Ω : Type*} [Fintype Ω] (S : Ω → Finset (X × X)) (a : ℕ)
    (hS : ∀ t, (Finset.univ.filter (fun w : Ω => t ∈ S w)).card ≤ a) :
    (∑ w : Ω, ∑ t ∈ S w, commonCount G t.1 t.2) ≤ a * (Fintype.card X * D^2) := by
  classical
  let f : X × X → ℕ := fun t => commonCount G t.1 t.2
  calc
    _ = ∑ w : Ω, ∑ t : X × X, if t ∈ S w then f t else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      rw [← Finset.sum_filter]
      have h : (Finset.univ.filter (fun t => t ∈ S w)) = S w := by ext; simp
      rw [h]
    _ = ∑ t : X × X, ∑ w : Ω, if t ∈ S w then f t else 0 := Finset.sum_comm
    _ ≤ ∑ t : X × X, a * f t := by
      apply Finset.sum_le_sum
      intro t _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (hS t)
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg (a * ·) (total_wedges G D hD)

end Regular

private theorem separable_sum {X Z : Type*} [Fintype X] [Fintype Z]
    (f : X → ℝ) (g : Z → ℝ) :
    (∑ t : X × Z, f t.1 * g t.2) = (∑ x, f x) * ∑ z, g z := by
  simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]

-- Two applications of Cauchy-Schwarz can control both kinds of mixed
-- triangles even when only one factor has few four-walks.
theorem cross_energy {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (A : X → Y → ℝ) (B : Z → Y → ℝ) :
    (∑ t : X × Z, (∑ y, A t.1 y * B t.2 y)^2) =
      ∑ s : Y × Y, (∑ x, A x s.1 * A x s.2) * ∑ z, B z s.1 * B z s.2 := by
  calc
    _ = ∑ t : X × Z, ∑ s : Y × Y,
        (A t.1 s.1 * B t.2 s.1) * (A t.1 s.2 * B t.2 s.2) := by
      apply Finset.sum_congr rfl
      intro t _
      exact (sq _).trans (separable_sum (fun y => A t.1 y * B t.2 y)
        (fun y => A t.1 y * B t.2 y)).symm
    _ = ∑ s : Y × Y, ∑ t : X × Z,
        (A t.1 s.1 * B t.2 s.1) * (A t.1 s.2 * B t.2 s.2) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← separable_sum (fun x => A x s.1 * A x s.2) (fun z => B z s.1 * B z s.2)]
      apply Finset.sum_congr rfl
      intro t _
      ring

end RectangleOverlay



end Problem

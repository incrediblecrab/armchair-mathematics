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

namespace IncAffine

variable {F A : Type} [Field F] (f : A → F)

abbrev Layer (A F : Type) := A × F × F

def Step (m : F) (x y : Layer A F) : Prop :=
  y.2.1 - x.2.1 = m * (f y.1 - f x.1) ∧
  y.2.2 - x.2.2 = m^2 * (f y.1 - f x.1)

theorem step_refl (m : F) (x : Layer A F) : Step f m x x := by
  simp [Step]

theorem step_symm {m : F} {x y : Layer A F} (h : Step f m x y) :
    Step f m y x := by
  constructor
  · linear_combination -h.1
  · linear_combination -h.2

theorem step_trans {m : F} {x y z : Layer A F}
    (h : Step f m x y) (k : Step f m y z) : Step f m x z := by
  constructor
  · linear_combination h.1 + k.1
  · linear_combination h.2 + k.2

theorem first_ne (hf : Function.Injective f) {m : F} {x y : Layer A F}
    (h : Step f m x y) (hne : x ≠ y) : f y.1 - f x.1 ≠ 0 := by
  intro e
  have ha := hf (sub_eq_zero.mp e)
  have hb : y.2.1 = x.2.1 := sub_eq_zero.mp (by simpa only [e,mul_zero] using h.1)
  have hc : y.2.2 = x.2.2 := sub_eq_zero.mp (by simpa only [e,mul_zero] using h.2)
  exact hne (Prod.ext ha (Prod.ext hb hc)).symm

theorem step_unique (hf : Function.Injective f) {i j : F} {x y : Layer A F}
    (h : Step f i x y) (k : Step f j x y) (hne : x ≠ y) : i = j := by
  have he : (i-j) * (f y.1 - f x.1) = 0 := by linear_combination k.1 - h.1
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (first_ne f hf h hne))

theorem triangle_axes (hf : Function.Injective f) {i j k : F} {x y z : Layer A F}
    (h : Step f i x y) (u : Step f j x z) (v : Step f k y z) (hne : x ≠ y) :
    i = j ∨ i = k := by
  have he : (i-j) * (i-k) * (f y.1 - f x.1) = 0 := by
    linear_combination -h.2 + (j+k)*h.1 + u.2 - (j+k)*u.1 - v.2 + (j+k)*v.1
  have he' := (mul_eq_zero.mp he).resolve_right (first_ne f hf h hne)
  exact (mul_eq_zero.mp he').imp sub_eq_zero.mp sub_eq_zero.mp

def lineEquiv (m : F) (x : Layer A F) :
    A ≃ {y : Layer A F // Step f m x y} where
  toFun a := ⟨(a, x.2.1 + m*(f a-f x.1), x.2.2 + m^2*(f a-f x.1)), by
    constructor <;> dsimp <;> ring⟩
  invFun y := y.val.1
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change x.2.1 + m*(f y.val.1-f x.1) = y.val.2.1
        linear_combination -y.property.1
      · change x.2.2 + m^2*(f y.val.1-f x.1) = y.val.2.2
        linear_combination -y.property.2

variable {I V : Type} (E : I → Set V) (m : I → F)

def Along (i : I) (p q : Layer A F × V) : Prop :=
  p.2 ∈ E i ∧ q.2 ∈ E i ∧ Step f (m i) p.1 q.1

variable (hf : Function.Injective f)
    (proper : ∀ i j x, x ∈ E i → x ∈ E j → m i = m j → i = j)
    (lin : ∀ i j x y, x ∈ E i → y ∈ E i → x ∈ E j → y ∈ E j → x ≠ y → i = j)

include hf proper lin in
theorem unique_axis {i j : I} {p q : Layer A F × V}
    (h : Along f E m i p q) (k : Along f E m j p q) (hne : p ≠ q) : i = j := by
  by_cases e : p.1 = q.1
  · exact lin i j p.2 q.2 h.1 h.2.1 k.1 k.2.1 (fun s => hne (Prod.ext e s))
  · exact proper i j p.2 h.1 k.1 (step_unique f hf h.2.2 k.2.2 e)

include hf proper in
theorem capture {i j k : I} {p q z : Layer A F × V}
    (h : Along f E m i p q) (u : Along f E m j p z) (v : Along f E m k q z)
    (hne : p.1 ≠ q.1) : Along f E m i p z := by
  rcases triangle_axes f hf h.2.2 u.2.2 v.2.2 hne with e | e
  · have eqij := proper i j p.2 h.1 u.1 e
    simpa only [eqij] using u
  · have eqik := proper i k q.2 h.2.1 v.1 e
    subst k
    exact ⟨h.1,v.2.1,step_trans f h.2.2 v.2.2⟩

include hf proper in
theorem common_neighbors_captured {i : I} {p q : Layer A F × V}
    (h : Along f E m i p q) (hne : p.1 ≠ q.1) :
    {z | (∃ j, Along f E m j p z) ∧ (∃ k, Along f E m k q z)} =
    {z | Along f E m i p z} := by
  ext z
  constructor
  · rintro ⟨⟨j,u⟩,⟨k,v⟩⟩
    exact capture f E m hf proper h u v hne
  · intro u
    exact ⟨⟨i,u⟩,⟨i,h.2.1,u.2.1,step_trans f (step_symm f h.2.2) u.2.2⟩⟩

end IncAffine



end Problem

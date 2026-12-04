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

section
variable {X Y : Type*}

noncomputable def exchangeFlag (R : X → Y → Prop) (x : X) (y : Y) : ℝ := by
  classical
  exact if R x y then 1 else 0

theorem exchangeFlag_diag (R : X → Y → Prop) (x : X) (y : Y) :
    exchangeFlag R x y * exchangeFlag R x y = exchangeFlag R x y := by
  classical
  by_cases h : R x y <;> simp [exchangeFlag, h]

theorem exchange_column_moment (R : X → Y → Prop) (T : Finset X) (L : Finset Y)
    (hpair : ∀ x ∈ T, ∀ z ∈ T, z ≠ x →
      ∑ y ∈ L, exchangeFlag R x y * exchangeFlag R z y ≤ 1) :
    ∑ y ∈ L, (∑ x ∈ T, exchangeFlag R x y)^2 ≤
      (T.card : ℝ) * (T.card - 1 : ℝ) + ∑ y ∈ L, ∑ x ∈ T, exchangeFlag R x y := by
  classical
  calc
    _ = ∑ x ∈ T, ∑ z ∈ T, ∑ y ∈ L, exchangeFlag R x y * exchangeFlag R z y := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := L) (t := T)]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      simp only [mul_comm]
    _ ≤ ∑ x ∈ T, ((T.card - 1 : ℝ) + ∑ y ∈ L, exchangeFlag R x y) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [← Finset.sum_erase_add T _ hx]
      simp only [exchangeFlag_diag]
      apply add_le_add ?_ le_rfl
      calc
        _ ≤ ∑ _z ∈ T.erase x, (1 : ℝ) := Finset.sum_le_sum (fun z hz =>
          hpair x hx z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1)
        _ = _ := by
          have ht : 1 ≤ T.card := Finset.card_pos.mpr ⟨x, hx⟩
          simp [Finset.card_erase_of_mem hx, Nat.cast_sub ht]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := T) (t := L)]
      simp [nsmul_eq_mul]; ring

theorem exchange_small_set_expands (R : X → Y → Prop) (T : Finset X) (L : Finset Y)
    (d : ℝ) (hd : 1 ≤ d) (ht : T.Nonempty)
    (hdegree : ∀ x ∈ T, d ≤ ∑ y ∈ L, exchangeFlag R x y)
    (hpair : ∀ x ∈ T, ∀ z ∈ T, z ≠ x →
      ∑ y ∈ L, exchangeFlag R x y * exchangeFlag R z y ≤ 1)
    (hsmall : (T.card - 1 : ℝ) < d^2 - d) :
    T.card < L.card := by
  classical
  let c : Y → ℝ := fun y => ∑ x ∈ T, exchangeFlag R x y
  have hm : (T.card : ℝ) * d ≤ ∑ y ∈ L, c y := by
    calc
      _ = ∑ _x ∈ T, d := by simp [nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, ∑ y ∈ L, exchangeFlag R x y := Finset.sum_le_sum hdegree
      _ = _ := Finset.sum_comm
  have hu : ∑ y ∈ L, (c y)^2 ≤
      (T.card : ℝ) * (T.card - 1 : ℝ) + ∑ y ∈ L, c y :=
    exchange_column_moment R T L hpair
  have hv : 0 ≤ ∑ y ∈ L, (c y - d)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he : ∑ y ∈ L, (c y - d)^2 =
      (∑ y ∈ L, (c y)^2) - 2*d*(∑ y ∈ L, c y) + (L.card : ℝ)*d^2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [he] at hv
  by_contra! hbad
  have hcard : (L.card : ℝ) ≤ T.card := by exact_mod_cast hbad
  have htpos : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr ht
  have h₁ := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*d-1 by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hcard (sq_nonneg d)
  have h₃ := mul_lt_mul_of_pos_left hsmall htpos
  nlinarith

theorem exchange_missed_columns (R : X → Y → Prop) (T : Finset X) (L Z : Finset Y)
    (b : ℝ) (ht : T.Nonempty) (hsize : (L.card : ℝ) = b^2)
    (hdegree : ∀ x ∈ T, ∑ y ∈ L, exchangeFlag R x y = b)
    (hpair : ∀ x ∈ T, ∀ z ∈ T, z ≠ x →
      ∑ y ∈ L, exchangeFlag R x y * exchangeFlag R z y ≤ 1)
    (hZ : Z ⊆ L) (hzero : ∀ y ∈ Z, ∑ x ∈ T, exchangeFlag R x y = 0) :
    (Z.card : ℝ) * T.card ≤ b^2*(b-1) := by
  classical
  let c : Y → ℝ := fun y => ∑ x ∈ T, exchangeFlag R x y
  let t : ℝ := T.card
  have htpos : 0 < t := by
    change 0 < (T.card : ℝ)
    exact_mod_cast Finset.card_pos.mpr ht
  have hm : ∑ y ∈ L, c y = t*b := by
    dsimp [c,t]
    rw [Finset.sum_comm, Finset.sum_congr rfl hdegree]
    simp [nsmul_eq_mul]
  have hu : ∑ y ∈ L, (c y)^2 ≤ t*(t-1)+t*b := by
    rw [← hm]
    exact exchange_column_moment R T L hpair
  have he : ∑ y ∈ L, (b*c y-t)^2 =
      b^2*(∑ y ∈ L, (c y)^2) - 2*b*t*(∑ y ∈ L, c y) + (L.card : ℝ)*t^2 := by
    simp only [sub_sq, mul_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← mul_assoc]
    ring
  have hlow : (Z.card : ℝ)*t^2 ≤ ∑ y ∈ L, (b*c y-t)^2 := by
    calc
      _ = ∑ _y ∈ Z, t^2 := by simp [nsmul_eq_mul]
      _ = ∑ y ∈ Z, (b*c y-t)^2 := by
        apply Finset.sum_congr rfl
        intro y hy
        change t^2 = (b*(∑ x ∈ T, exchangeFlag R x y)-t)^2
        rw [hzero y hy]
        ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hZ (fun _ _ _ => sq_nonneg _)
  rw [he, hm, hsize] at hlow
  change (Z.card : ℝ)*t ≤ b^2*(b-1)
  by_contra! hbad
  have h₁ := mul_lt_mul_of_pos_right hbad htpos
  have h₂ := mul_le_mul_of_nonneg_left hu (sq_nonneg b)
  nlinarith

theorem exchange_pure_phase_gap {b t z m a : ℝ} (hb : 0 < b) (hz : 0 ≤ z)
    (ht : 4*b ≤ t) (hmiss : z*t ≤ b^2*(b-1)) (hpoints : t ≤ a)
    (hgap : a + 4*b < m) (hm : b^2/2 ≤ m) : t + z < m := by
  by_cases h : t ≤ b^2/4
  · have hlt : z < b^2/4 := by
      by_contra! hbad
      have hh := mul_le_mul hbad ht (by linarith : 0 ≤ 4*b) hz
      nlinarith [sq_pos_of_pos hb]
    linarith
  · have hlt : z < 4*b := by
      by_contra! hbad
      have hh := mul_le_mul hbad (le_of_not_ge h) (by positivity : 0 ≤ b^2/4) hz
      nlinarith [sq_pos_of_pos hb]
    linarith

end



end Problem

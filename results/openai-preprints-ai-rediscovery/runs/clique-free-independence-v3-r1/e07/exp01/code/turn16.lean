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

namespace DeletionProfile
open Filter Set
open scoped Topology
noncomputable section

def qSlope (v H w : ℝ) : ℝ :=
  -2 + (4-H)*v/20 + (401/5)*w/v

def highShare (v H w : ℝ) : ℝ :=
  (9*v + 3 + 2*qSlope v H w)/(12*v)

theorem slope_bounds {v H w : ℝ} (hv : 20 ≤ v) (hH : 7 ≤ H) (hH' : H ≤ 9)
    (hw : 0 ≤ w) (hw' : w ≤ 1/4) :
    -2-v/4 ≤ qSlope v H w ∧ qSlope v H w ≤ -3*v/20 := by
  have hp : 0 < v := by linarith
  have hlo : 0 ≤ (401/5 : ℝ)*w/v := by positivity
  have hhi : (401/5 : ℝ)*w/v ≤ 2 := by
    apply (div_le_iff₀ hp).mpr
    linarith
  unfold qSlope
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hH') hp.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hH) hp.le]

theorem share_bounds {v H w : ℝ} (hv : 20 ≤ v) (hH : 7 ≤ H) (hH' : H ≤ 9)
    (hw : 0 ≤ w) (hw' : w ≤ 1/4) :
    1/2 < highShare v H w ∧ highShare v H w < 3/4 := by
  obtain ⟨hl,hu⟩ := slope_bounds hv hH hH' hw hw'
  have hp : 0 < 12*v := by linarith
  unfold highShare
  constructor
  · apply (lt_div_iff₀ hp).mpr
    linarith
  · apply (div_lt_iff₀ hp).mpr
    linarith

theorem feasible_mass {s v h H g : ℝ} (hs : 0 < s) (hv : 0 < v)
    (hvs : v ≤ (21/20)*s) (hh : 19 ≤ h) (hH : 7 ≤ H) (hH' : H ≤ 9)
    (hg : 0 < g) (hg' : g ≤ 3/4) :
    0 < H*g*v^2/(h*s^2) ∧ H*g*v^2/(h*s^2) < 1/2 := by
  have hh' : 0 < h := by linarith
  have hHpos : 0 < H := by linarith
  refine ⟨by positivity, (div_lt_iff₀ (mul_pos hh' (sq_pos_of_pos hs))).mpr ?_⟩
  have ha := mul_le_mul hH' hg' hg.le (by norm_num : (0:ℝ) ≤ 9)
  have he := mul_self_le_mul_self hv.le hvs
  have hb := mul_le_mul ha (show v^2 ≤ ((21/20)*s)^2 by nlinarith only [he])
    (sq_nonneg v) (by norm_num : (0:ℝ) ≤ 9*(3/4))
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg s), sq_pos_of_pos hs]

theorem neutral_density_moments (v H w : ℝ) (hv : 0 < v) :
    let A := 40*v+1
    let B := 2*(1604*(v^2+w)-H*v^2)/(40*v)
    let C := 3*(37+4*highShare v H w)*v
    B-2*A = qSlope v H w ∧ 2*B-A-C = 0 := by
  dsimp only
  unfold highShare qSlope
  constructor <;> field_simp [hv.ne'] <;> ring

theorem barrier_slope {v q f f' : ℝ} (hv : 20 ≤ v)
    (hlo : -2-v/4 ≤ q) (hhi : q ≤ -3*v/20)
    (hstep : -40*v ≤ q*f - (40*v+1+q)*v*f') (hf : 800/3 < f) :
    f' < 0 := by
  have hv' : 0 < v := by linarith
  have ha : 0 < 40*v+1+q := by linarith
  have hq : q < 0 := by linarith
  have hbad : q*f < -40*v := calc
    q*f < q*(800/3) := mul_lt_mul_of_neg_left hf hq
    _ ≤ -40*v := by linarith
  by_contra! hc
  have := mul_nonneg (mul_nonneg ha.le hv'.le) hc
  linarith

theorem potential_upper_bound {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hc : Continuous (deriv f))
    (hstep : ∀ v : ℚ, 20 ≤ (v:ℝ) → ∃ q : ℝ,
      -2-(v:ℝ)/4 ≤ q ∧ q ≤ -3*(v:ℝ)/20 ∧
      -40*(v:ℝ) ≤ q*f v - (40*(v:ℝ)+1+q)*(v:ℝ)*deriv f v)
    {x : ℝ} (hx : 20 ≤ x) : f x ≤ max (800/3) (f 20) := by
  let M := max (800/3 : ℝ) (f 20)
  have hder : ∀ y : ℝ, 20 < y → M < f y → deriv f y ≤ 0 := by
    intro y hy hyf
    by_contra! hpos
    let U : Set ℝ := (Ioi 20 ∩ f ⁻¹' Ioi M) ∩ deriv f ⁻¹' Ioi 0
    have hopen : IsOpen U :=
      (isOpen_Ioi.inter (isOpen_Ioi.preimage hf.continuous)).inter (isOpen_Ioi.preimage hc)
    have hne : U.Nonempty := ⟨y, ⟨hy, hyf⟩, hpos⟩
    obtain ⟨v,hv⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hopen hne
    obtain ⟨⟨hv20, hvM⟩, hvd⟩ := hv
    obtain ⟨q,hl,hu,hs⟩ := hstep v hv20.le
    exact (not_lt_of_ge (barrier_slope hv20.le hl hu hs
      (lt_of_le_of_lt (le_max_left _ _) hvM)).le) hvd
  let S : Set ℝ := Icc 20 x ∩ f ⁻¹' Iic M
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.preimage hf.continuous)
  have h20 : (20 : ℝ) ∈ S := ⟨⟨le_rfl,hx⟩, (le_max_right (800/3 : ℝ) (f 20))⟩
  obtain ⟨a, ha, hmax⟩ := hs.exists_isMaxOn ⟨20,h20⟩ continuous_id.continuousOn
  have hgood : ∀ y, a < y → y ≤ x → M < f y := by
    intro y hya hyx
    by_contra! hy
    have hyS : y ∈ S := ⟨⟨ha.1.1.trans hya.le, hyx⟩,hy⟩
    exact hya.not_ge (hmax hyS)
  have hanti : AntitoneOn f (Icc a x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf.continuous.continuousOn hf.differentiableOn
    intro y hy
    rw [interior_Icc] at hy
    exact hder y (lt_of_le_of_lt ha.1.1 hy.1) (hgood y hy.1 hy.2.le)
  exact (hanti ⟨le_rfl, ha.1.2⟩ ⟨ha.1.2, le_rfl⟩ ha.1.2).trans ha.2

end
end DeletionProfile



end Problem

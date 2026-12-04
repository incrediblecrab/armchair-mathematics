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

/-- Among any good half of the port permutations, some overlay can be made
monochromatic on every clique by deleting at most `4 * u * v` vertices.
For disjoint copies of two gadgets, `u` and `v` depend only on the gadget
sizes, not on the number of copies. The repair is an induced restriction,
so it does not introduce any new independent sets. -/
theorem clique_safe_port_overlay
    {V A B : Type*} [Fintype V] [DecidableEq V] [DecidableEq A] [DecidableEq B]
    (a : V → A) (b : V → B) (u v : ℕ) (hn : 2 ≤ Fintype.card V)
    (ha : ∀ x, ((Finset.univ.erase x).filter (fun y => a y = a x)).card ≤ u)
    (hb : ∀ x, ((Finset.univ.erase x).filter (fun y => b y = b x)).card ≤ v)
    (good : Finset (Equiv.Perm V))
    (hgood : Fintype.card (Equiv.Perm V) ≤ 2 * good.card) :
    ∃ σ ∈ good, ∃ W : Finset V, Fintype.card V - W.card ≤ 4 * u * v ∧
      ∀ (G H : SimpleGraph V),
        (∀ ⦃x y⦄, G.Adj x y → a x = a y) →
        (∀ ⦃x y⦄, H.Adj x y → b (σ x) = b (σ y)) →
        ∀ s : Set V, s ⊆ (W : Set V) → (G ⊔ H).IsClique s →
          G.IsClique s ∨ H.IsClique s := by
  classical
  let n := Fintype.card V
  let N := Fintype.card (Equiv.Perm V)
  let hit (σ : Equiv.Perm V) (x y : V) : ℕ :=
    if b (σ y) = b (σ x) then 1 else 0
  let T (x y : V) := ∑ σ : Equiv.Perm V, hit σ x y
  have same (x y z : V) (hy : y ≠ x) (hz : z ≠ x) : T x y = T x z := by
    let e : Equiv.Perm V := Equiv.swap y z
    let p : Equiv.Perm (Equiv.Perm V) :=
      { toFun := fun σ => e.trans σ
        invFun := fun σ => e.symm.trans σ
        left_inv := by
          intro σ
          apply Equiv.ext
          intro i
          change σ (e (e.symm i)) = σ i
          rw [e.apply_symm_apply]
        right_inv := by
          intro σ
          apply Equiv.ext
          intro i
          change σ (e.symm (e i)) = σ i
          rw [e.symm_apply_apply] }
    have ex : e x = x := Equiv.swap_apply_of_ne_of_ne hy.symm hz.symm
    have ey : e y = z := Equiv.swap_apply_left y z
    calc
      T x y = ∑ σ : Equiv.Perm V, hit (p σ) x y :=
        (p.sum_comp (fun σ : Equiv.Perm V => hit σ x y)).symm
      _ = T x z := by
        unfold T
        apply Finset.sum_congr rfl
        intro σ _
        change (if b (σ (e y)) = b (σ (e x)) then (1 : ℕ) else 0) =
          (if b (σ z) = b (σ x) then 1 else 0)
        rw [ex, ey]
  have point (σ : Equiv.Perm V) (x : V) :
      (∑ z ∈ Finset.univ.erase x, hit σ x z) ≤ v := by
    let E := (Finset.univ.erase x).filter (fun z => b (σ z) = b (σ x))
    have hmap : E.image σ ⊆
        (Finset.univ.erase (σ x)).filter (fun w => b w = b (σ x)) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hz₀, hz₁⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hz₀).1 (σ.injective h), Finset.mem_univ _⟩, hz₁⟩
    calc
      (∑ z ∈ Finset.univ.erase x, hit σ x z) = ∑ _z ∈ E, (1 : ℕ) := by
        simp only [E, hit, Finset.sum_filter]
      _ = E.card := by simp
      _ = (E.image σ).card := (Finset.card_image_of_injective E σ.injective).symm
      _ ≤ v := (Finset.card_le_card hmap).trans (hb (σ x))
  have pairBound (x y : V) (hy : y ≠ x) : (n - 1) * T x y ≤ N * v := by
    calc
      (n - 1) * T x y = ∑ _z ∈ Finset.univ.erase x, T x y := by
        simp [n, Finset.card_erase_of_mem (Finset.mem_univ x), nsmul_eq_mul]
      _ = ∑ z ∈ Finset.univ.erase x, T x z :=
        Finset.sum_congr rfl fun z hz => same x y z hy (Finset.mem_erase.mp hz).1
      _ = ∑ σ : Equiv.Perm V, ∑ z ∈ Finset.univ.erase x, hit σ x z := by
        unfold T
        rw [Finset.sum_comm]
      _ ≤ ∑ _σ : Equiv.Perm V, v := Finset.sum_le_sum fun σ _ => point σ x
      _ = N * v := by simp [N, nsmul_eq_mul]
  let R (x : V) := (Finset.univ.erase x).filter (fun y => a y = a x)
  let C (σ : Equiv.Perm V) (x : V) := ∑ y ∈ R x, hit σ x y
  let cost (σ : Equiv.Perm V) := ∑ x : V, C σ x
  have row (x : V) : (n - 1) * (∑ σ : Equiv.Perm V, C σ x) ≤ u * (N * v) := by
    calc
      (n - 1) * (∑ σ : Equiv.Perm V, C σ x) = ∑ y ∈ R x, (n - 1) * T x y := by
        dsimp only [C, T]
        rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _y ∈ R x, N * v := Finset.sum_le_sum fun y hy =>
        pairBound x y (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1
      _ ≤ u * (N * v) := by
        simpa [R, nsmul_eq_mul] using Nat.mul_le_mul_right (N * v) (ha x)
  have total : (n - 1) * (∑ σ : Equiv.Perm V, cost σ) ≤ n * (u * (N * v)) := by
    calc
      (n - 1) * (∑ σ : Equiv.Perm V, cost σ) =
          ∑ x : V, (n - 1) * (∑ σ : Equiv.Perm V, C σ x) := by
        dsimp only [cost]
        rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _x : V, u * (N * v) := Finset.sum_le_sum fun x _ => row x
      _ = n * (u * (N * v)) := by simp [n, nsmul_eq_mul]
  obtain ⟨σ, hσ, hc⟩ : ∃ σ ∈ good, cost σ ≤ 4 * u * v := by
    have hn₂ : 2 ≤ n := hn
    have hn' : n ≤ 2 * (n - 1) := by omega
    have sub : (∑ σ ∈ good, cost σ) ≤ ∑ σ : Equiv.Perm V, cost σ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good)
        (fun _ _ _ => Nat.zero_le _)
    have lim : (n - 1) * (∑ σ ∈ good, cost σ) ≤
        (n - 1) * (good.card * (4 * u * v)) := calc
      _ ≤ (n - 1) * (∑ σ : Equiv.Perm V, cost σ) := Nat.mul_le_mul_left _ sub
      _ ≤ n * (u * (N * v)) := total
      _ ≤ (2 * (n - 1)) * (u * ((2 * good.card) * v)) :=
        Nat.mul_le_mul hn' (Nat.mul_le_mul_left u (Nat.mul_le_mul_right v hgood))
      _ = _ := by ring
    have avg : (∑ σ ∈ good, cost σ) ≤ good.card * (4 * u * v) := by
      by_contra! h
      exact (not_lt_of_ge lim) (Nat.mul_lt_mul_of_pos_left h (by omega))
    have hp : 0 < Fintype.card (Equiv.Perm V) := Fintype.card_pos
    have hg : 0 < good.card := by omega
    by_contra! hbad
    have low : good.card * (4 * u * v + 1) ≤ ∑ σ ∈ good, cost σ := calc
      _ = ∑ _σ ∈ good, (4 * u * v + 1) := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun τ hτ => hbad τ hτ
    rw [Nat.mul_succ] at low
    omega
  let W := (Finset.univ : Finset V).filter (fun x => C σ x = 0)
  let D := (Finset.univ : Finset V) \ W
  have size : n - W.card ≤ cost σ := calc
    n - W.card = D.card := by
      symm
      simpa [D, n] using Finset.card_sdiff_of_subset (Finset.subset_univ W)
    _ = ∑ _x ∈ D, (1 : ℕ) := by simp
    _ ≤ ∑ x ∈ D, C σ x := by
      apply Finset.sum_le_sum
      intro x hx
      have h : C σ x ≠ 0 := fun he =>
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      omega
    _ ≤ cost σ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
      (fun _ _ _ => Nat.zero_le _)
  have inj : Set.InjOn (fun x => (a x, b (σ x))) (W : Set V) := by
    intro x hx y _ hxy
    by_contra hne
    have hy : y ∈ R x := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩, (congrArg Prod.fst hxy).symm⟩
    have he : b (σ y) = b (σ x) := (congrArg Prod.snd hxy).symm
    have hle : hit σ x y ≤ C σ x :=
      Finset.single_le_sum (f := fun z => hit σ x z) (fun _ _ => Nat.zero_le _) hy
    have hz : C σ x = 0 := (Finset.mem_filter.mp (show x ∈ W from hx)).2
    simpa [hit, he, hz] using hle
  refine ⟨σ, hσ, W, size.trans hc, ?_⟩
  intro G H hG hH s hs hcl
  have edge {x y : V} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
      G.Adj x y ∨ H.Adj x y := hcl hx hy hne
  by_cases allRow : ∀ x ∈ s, ∀ y ∈ s, a x = a y
  · left
    intro x hx y hy hne
    rcases edge hx hy hne with g | h
    · exact g
    · exact (hne (inj (hs hx) (hs hy) (Prod.ext (allRow x hx y hy) (hH h)))).elim
  · push_neg at allRow
    obtain ⟨x, hx, y, hy, hxy⟩ := allRow
    have col {z w : V} (hz : z ∈ s) (hw : w ∈ s) (hd : a z ≠ a w) :
        b (σ z) = b (σ w) := by
      rcases edge hz hw (fun h => hd (congrArg a h)) with g | h
      · exact (hd (hG g)).elim
      · exact hH h
    have cxy := col hx hy hxy
    have fixedCol (z : V) (hz : z ∈ s) : b (σ z) = b (σ x) := by
      by_cases e : a z = a x
      · exact (col hz hy (fun h => hxy (e.symm.trans h))).trans cxy.symm
      · exact col hz hx e
    right
    intro z hz w hw hne
    rcases edge hz hw hne with g | h
    · exact (hne (inj (hs hz) (hs hw)
        (Prod.ext (hG g) ((fixedCol z hz).trans (fixedCol w hw).symm)))).elim
    · exact h



end Problem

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

private def portCollisionRow {V : Type*} [DecidableEq V]
    (R B : V → Finset V) (σ : Equiv.Perm V) (x : V) : ℕ :=
  ∑ y ∈ (R x).erase x, if σ y ∈ B (σ x) then 1 else 0

private theorem port_collision_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    (R B : V → Finset V) (b : ℕ) (hb : ∀ z, (B z).card ≤ b) (x : V) :
    (Fintype.card V - 1) * (∑ σ : Equiv.Perm V, portCollisionRow R B σ x) ≤
      (R x).card * (Fintype.card (Equiv.Perm V) * b) := by
  classical
  let n := Fintype.card V
  let N := Fintype.card (Equiv.Perm V)
  let hit (σ : Equiv.Perm V) (y : V) : ℕ := if σ y ∈ B (σ x) then 1 else 0
  let T (y : V) := ∑ σ : Equiv.Perm V, hit σ y
  have same (y z : V) (hy : y ≠ x) (hz : z ≠ x) : T y = T z := by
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
      T y = ∑ σ : Equiv.Perm V, hit (p σ) y :=
        (Equiv.sum_comp p (fun σ : Equiv.Perm V => hit σ y)).symm
      _ = T z := by
        apply Finset.sum_congr rfl
        intro σ _
        change (if σ (e y) ∈ B (σ (e x)) then (1 : ℕ) else 0) =
          (if σ z ∈ B (σ x) then 1 else 0)
        rw [ex, ey]
  have point (σ : Equiv.Perm V) : (∑ z ∈ Finset.univ.erase x, hit σ z) ≤ b := by
    let E := (Finset.univ.erase x).filter (fun z => σ z ∈ B (σ x))
    have hmap : E.image σ ⊆ B (σ x) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hz).2
    calc
      (∑ z ∈ Finset.univ.erase x, hit σ z) = ∑ _z ∈ E, (1 : ℕ) := by
        simp only [E, hit, Finset.sum_filter]
      _ = E.card := by simp
      _ = (E.image σ).card := (Finset.card_image_of_injective E σ.injective).symm
      _ ≤ b := (Finset.card_le_card hmap).trans (hb (σ x))
  have pairBound (y : V) (hy : y ≠ x) : (n - 1) * T y ≤ N * b := by
    calc
      (n - 1) * T y = ∑ _z ∈ Finset.univ.erase x, T y := by
        simp [n, Finset.card_erase_of_mem (Finset.mem_univ x)]
      _ = ∑ z ∈ Finset.univ.erase x, T z :=
        Finset.sum_congr rfl fun z hz => same y z hy (Finset.mem_erase.mp hz).1
      _ = ∑ σ : Equiv.Perm V, ∑ z ∈ Finset.univ.erase x, hit σ z := by
        unfold T
        rw [Finset.sum_comm]
      _ ≤ ∑ _σ : Equiv.Perm V, b := Finset.sum_le_sum fun σ _ => point σ
      _ = N * b := by simp [N]
  calc
    _ = ∑ y ∈ (R x).erase x, (n - 1) * T y := by
      dsimp only [T, hit, portCollisionRow]
      rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ _y ∈ (R x).erase x, N * b := Finset.sum_le_sum fun y hy =>
      pairBound y (Finset.mem_erase.mp hy).1
    _ = ((R x).erase x).card * (N * b) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset _ _))

/-- Clique-safe superposition without a bound on component size. In particular,
the first factor can be an already assembled, connected overlay. Charge a blue
edge against a red edge or two-step walk, and a red edge against a blue
two-step walk. The exceptional vertex budget is independent of the order of
either graph and holds even when the allowed permutations are chosen to
control independent sets. -/
theorem clique_safe_degree_overlay
    {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (d e : ℕ)
    (hn : 2 ≤ Fintype.card V)
    (hd : ∀ x, ((Finset.univ : Finset V).filter (G.Adj x)).card ≤ d)
    (he : ∀ x, ((Finset.univ : Finset V).filter (H.Adj x)).card ≤ e)
    (good : Finset (Equiv.Perm V))
    (hgood : Fintype.card (Equiv.Perm V) ≤ 2 * good.card) :
    ∃ σ ∈ good, ∃ W : Finset V,
      Fintype.card V - W.card ≤ 4 * (d * e * (1 + d + e)) ∧
      ∀ s : Set V, s ⊆ (W : Set V) →
        (G ⊔ H.comap (σ : V → V)).IsClique s →
        G.IsClique s ∨ (H.comap (σ : V → V)).IsClique s := by
  classical
  let R (x : V) := (Finset.univ : Finset V).filter (G.Adj x)
  let B (x : V) := (Finset.univ : Finset V).filter (H.Adj x)
  let R₂ (x : V) := R x ∪ (R x).biUnion R
  let B₂ (x : V) := (B x).biUnion B
  have hr (x : V) : (R x).card ≤ d := hd x
  have hb (x : V) : (B x).card ≤ e := he x
  have twoHop (U : V → Finset V) (a : ℕ) (ha : ∀ y, (U y).card ≤ a) (x : V) :
      ((U x).biUnion U).card ≤ a * a := calc
    _ ≤ ∑ y ∈ U x, (U y).card := by
      first
      | exact Finset.card_biUnion_le
      | exact Finset.card_biUnion_le _ _
      | exact?
    _ ≤ ∑ _y ∈ U x, a := Finset.sum_le_sum fun y _ => ha y
    _ = (U x).card * a := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (ha x)
  have hr₂ (x : V) : (R₂ x).card ≤ d + d*d :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (hr x) (twoHop R d hr x))
  have hb₂ (x : V) : (B₂ x).card ≤ e*e := twoHop B e hb x
  let n := Fintype.card V
  let N := Fintype.card (Equiv.Perm V)
  let M := d * e * (1 + d + e)
  let cost (σ : Equiv.Perm V) (x : V) :=
    portCollisionRow R₂ B σ x + portCollisionRow R B₂ σ x
  let K (σ : Equiv.Perm V) := ∑ x : V, cost σ x
  have row (x : V) : (n - 1) * (∑ σ : Equiv.Perm V, cost σ x) ≤ N * M := by
    dsimp only [cost]
    rw [Finset.sum_add_distrib, Nat.mul_add]
    calc
      _ ≤ (d + d*d) * (N * e) + d * (N * (e*e)) :=
        Nat.add_le_add
          ((port_collision_row_sum R₂ B e hb x).trans
            (Nat.mul_le_mul_right _ (hr₂ x)))
          ((port_collision_row_sum R B₂ (e*e) hb₂ x).trans
            (Nat.mul_le_mul_right _ (hr x)))
      _ = N * M := by dsimp only [M]; ring
  have total : (n - 1) * (∑ σ : Equiv.Perm V, K σ) ≤ n * (N * M) := calc
    _ = ∑ x : V, (n - 1) * (∑ σ : Equiv.Perm V, cost σ x) := by
      dsimp only [K]
      rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ _x : V, N * M := Finset.sum_le_sum fun x _ => row x
    _ = n * (N * M) := by simp [n]
  obtain ⟨σ, hσ, hc⟩ : ∃ σ ∈ good, K σ ≤ 4*M := by
    have hn₂ : 2 ≤ n := hn
    have hn' : n ≤ 2 * (n - 1) := by omega
    have sub : (∑ σ ∈ good, K σ) ≤ ∑ σ : Equiv.Perm V, K σ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good)
        (fun _ _ _ => Nat.zero_le _)
    have lim : (n - 1) * (∑ σ ∈ good, K σ) ≤ (n - 1) * (good.card * (4*M)) := calc
      _ ≤ (n - 1) * (∑ σ : Equiv.Perm V, K σ) := Nat.mul_le_mul_left _ sub
      _ ≤ n * (N * M) := total
      _ ≤ (2 * (n - 1)) * ((2 * good.card) * M) :=
        Nat.mul_le_mul hn' (Nat.mul_le_mul_right M hgood)
      _ = _ := by ring
    have avg : (∑ σ ∈ good, K σ) ≤ good.card * (4*M) := by
      by_contra! h
      exact (not_lt_of_ge lim) (Nat.mul_lt_mul_of_pos_left h (by omega))
    have hp : 0 < Fintype.card (Equiv.Perm V) := Fintype.card_pos
    have hg : 0 < good.card := by omega
    by_contra! hbad
    have low : good.card * (4*M + 1) ≤ ∑ σ ∈ good, K σ := calc
      _ = ∑ _σ ∈ good, (4*M + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun τ hτ => hbad τ hτ
    rw [Nat.mul_succ] at low
    omega
  let W := (Finset.univ : Finset V).filter (fun x => cost σ x = 0)
  let D := (Finset.univ : Finset V) \ W
  have size : n - W.card ≤ K σ := calc
    n - W.card = D.card := by
      symm
      simpa [D, n] using Finset.card_sdiff_of_subset (Finset.subset_univ W)
    _ = ∑ _x ∈ D, (1 : ℕ) := by simp
    _ ≤ ∑ x ∈ D, cost σ x := by
      apply Finset.sum_le_sum
      intro x hx
      have hk : cost σ x ≠ 0 := fun h =>
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    _ ≤ K σ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
      (fun _ _ _ => Nat.zero_le _)
  have pays {U T : V → Finset V} {x y : V} (hy : y ≠ x)
      (hu : y ∈ U x) (ht : σ y ∈ T (σ x)) : 1 ≤ portCollisionRow U T σ x := by
    have h := Finset.single_le_sum
      (f := fun z : V => if σ z ∈ T (σ x) then (1 : ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hy, hu⟩)
    simpa only [portCollisionRow, if_pos ht] using h
  have red {x y : V} (h : G.Adj x y) : y ∈ R x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have blue {x y : V} (h : H.Adj x y) : y ∈ B x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  refine ⟨σ, hσ, W, size.trans hc, ?_⟩
  intro s hs hcl
  have edge {x y : V} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
      G.Adj x y ∨ H.Adj (σ x) (σ y) := hcl hx hy hne
  have noMix {x y z : V} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
      (g : G.Adj x y) (h : H.Adj (σ x) (σ z)) : False := by
    have hyx : y ≠ x := by rintro rfl; simpa using g
    have hzx : z ≠ x := by rintro rfl; simpa using h
    have hzero : cost σ x = 0 :=
      (Finset.mem_filter.mp (show x ∈ W from hs hx)).2
    change portCollisionRow R₂ B σ x + portCollisionRow R B₂ σ x = 0 at hzero
    have dieR (ht : z ∈ R₂ x) : False := by
      have hpay : 1 ≤ portCollisionRow R₂ B σ x := pays hzx ht (blue h)
      omega
    by_cases eyz : y = z
    · exact dieR (Finset.mem_union.mpr (Or.inl (eyz ▸ red g)))
    · rcases edge hy hz eyz with gyz | byz
      · exact dieR (Finset.mem_union.mpr (Or.inr
          (Finset.mem_biUnion.mpr ⟨y, red g, red gyz⟩)))
      · have hbzy : H.Adj (σ z) (σ y) := byz.symm
        have ht : σ y ∈ B₂ (σ x) :=
          Finset.mem_biUnion.mpr ⟨σ z, blue h, blue hbzy⟩
        have hpay : 1 ≤ portCollisionRow R B₂ σ x := pays hyx (red g) ht
        omega
  by_cases hred : ∃ u ∈ s, ∃ v ∈ s, G.Adj u v
  · obtain ⟨u, hu, v, hv, guv⟩ := hred
    have incident (z : V) (hz : z ∈ s) : ∃ w ∈ s, G.Adj z w := by
      by_cases ez : z = u
      · subst z
        exact ⟨v, hv, guv⟩
      · rcases edge hu hz ez.symm with gz | bz
        · exact ⟨u, hu, gz.symm⟩
        · exact (noMix hu hv hz guv bz).elim
    left
    intro z hz w hw hne
    rcases edge hz hw hne with gz | bz
    · exact gz
    · obtain ⟨a, ha, ga⟩ := incident z hz
      exact (noMix hz ha hw ga bz).elim
  · right
    intro x hx y hy hne
    exact (edge hx hy hne).resolve_left (fun g => hred ⟨x, hx, y, hy, g⟩)



end Problem

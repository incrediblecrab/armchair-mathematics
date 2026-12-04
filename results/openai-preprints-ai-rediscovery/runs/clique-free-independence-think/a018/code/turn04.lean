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

private theorem tripod_swap {A B : Type*} (X : Finset A) (Y : Finset B)
    (p : A → B → Prop) [∀ x y, Decidable (p x y)] :
    (∑ x ∈ X, (Y.filter (fun y => p x y)).card) =
      ∑ y ∈ Y, (X.filter (fun x => p x y)).card := by
  calc
    _ = ∑ x ∈ X, ∑ y ∈ Y, if p x y then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ y ∈ Y, ∑ x ∈ X, if p x y then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_filter]
      simp

private theorem tripod_subcount {V : Type*} [DecidableEq V]
    (W B : Finset V) (t : ℕ) (h : B ⊆ W) :
    ((W.powersetCard t).filter (fun T => T ⊆ B)).card = B.card.choose t := by
  have he : (W.powersetCard t).filter (fun T => T ⊆ B) = B.powersetCard t := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun z => ⟨z.2, z.1.2⟩, fun z => ⟨⟨z.1.trans h, z.2⟩, z.1⟩⟩
  rw [he, Finset.card_powersetCard]

private theorem tripod_choose_tangent (a d s : ℕ) :
    a.choose (s+1) + d * a.choose s ≤ d.choose (s+1) + a * a.choose s := by
  have gap (b j : ℕ) :
      b.choose (s+1) + j * b.choose s ≤ (b+j).choose (s+1) ∧
      (b+j).choose (s+1) ≤ b.choose (s+1) + j * (b+j).choose s := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h₁ : b.choose s ≤ (b+j).choose s := Nat.choose_le_choose _ (by omega)
      have h₂ : (b+j).choose s ≤ (b+j+1).choose s := Nat.choose_le_choose _ (by omega)
      have h₃ := Nat.mul_le_mul_left j h₂
      simp only [Nat.add_succ, Nat.choose_succ_succ, Nat.succ_mul]
      simp only [Nat.add_zero, Nat.succ_eq_add_one] at *
      omega
  rcases le_total a d with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have hg := (gap a j).1
    rw [Nat.add_mul]
    omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have hg := (gap d j).2
    rw [Nat.add_mul]
    omega

private theorem tripod_choose_upper (h s : ℕ) :
    h.choose (s+1) ≤ h * h.choose s := by
  induction h with
  | zero => simp
  | succ h ih =>
    have he : h.choose s ≤ (h+1).choose s := Nat.choose_le_choose _ (by omega)
    have hm := Nat.mul_le_mul_left h he
    rw [Nat.choose_succ_succ, Nat.succ_mul]
    simp only [Nat.succ_eq_add_one] at *
    omega

private theorem tripod_link {V : Type*} [DecidableEq V] (W : Finset V)
    (M : V → Finset V) (hM : ∀ x ∈ W, M x ⊆ W) (a s u : ℕ)
    (hd : a * W.card < ∑ x ∈ W, (M x).card)
    (hc : (u-1) * W.card.choose s < a.choose (s+1)) :
    ∃ A ∈ W.powersetCard (s+1), u ≤ (W.filter (fun x => A ⊆ M x)).card := by
  classical
  have hp : 0 < W.card := by
    by_contra! h
    have he : W = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he] at hd
  have hj : W.card * a.choose (s+1) ≤ ∑ x ∈ W, (M x).card.choose (s+1) := by
    have hh : W.card * a.choose (s+1) + (∑ x ∈ W, (M x).card) * a.choose s ≤
        (∑ x ∈ W, (M x).card.choose (s+1)) + W.card * (a * a.choose s) := by
      calc
        _ = ∑ x ∈ W, (a.choose (s+1) + (M x).card * a.choose s) := by
          simp [Finset.sum_add_distrib, Finset.sum_mul, nsmul_eq_mul]
        _ ≤ ∑ x ∈ W, ((M x).card.choose (s+1) + a * a.choose s) :=
          Finset.sum_le_sum (fun x _ => tripod_choose_tangent a (M x).card s)
        _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
    have hm : W.card * (a * a.choose s) ≤ (∑ x ∈ W, (M x).card) * a.choose s := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        Nat.mul_le_mul_right (a.choose s) hd.le
    omega
  by_contra hn
  have hb (A : Finset V) (hA : A ∈ W.powersetCard (s+1)) :
      (W.filter (fun x => A ⊆ M x)).card ≤ u-1 := by
    have h : ¬ u ≤ (W.filter (fun x => A ⊆ M x)).card := fun hu => hn ⟨A, hA, hu⟩
    omega
  have hbad : W.card * a.choose (s+1) ≤ (u-1) * W.card.choose (s+1) := by
    calc
      _ ≤ _ := hj
      _ = ∑ x ∈ W, ((W.powersetCard (s+1)).filter (fun A => A ⊆ M x)).card :=
        Finset.sum_congr rfl (fun x hx => (tripod_subcount W (M x) _ (hM x hx)).symm)
      _ = ∑ A ∈ W.powersetCard (s+1), (W.filter (fun x => A ⊆ M x)).card :=
        tripod_swap W (W.powersetCard (s+1)) (fun x A => A ⊆ M x)
      _ ≤ ∑ _A ∈ W.powersetCard (s+1), (u-1) := Finset.sum_le_sum hb
      _ = _ := by simp [Nat.mul_comm]
  apply (not_lt_of_ge hbad)
  calc
    (u-1) * W.card.choose (s+1) ≤ (u-1) * (W.card * W.card.choose s) :=
      Nat.mul_le_mul_left _ (tripod_choose_upper _ _)
    _ = W.card * ((u-1) * W.card.choose s) := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_left hc hp

theorem weighted_books_force_tripod {V : Type*} [Fintype V] [DecidableEq V]
    (N : V → Finset V) (hsym : ∀ {v w}, w ∈ N v → v ∈ N w)
    (t s u a D : ℕ) (ht : 0 < t) (hD : ∀ x, (N x).card ≤ D)
    (hkst : (u-1) * D.choose s < a.choose (s+1))
    (hbooks : a * (∑ x : V, (N x).card.choose t) <
      ∑ x : V, ∑ y ∈ N x, (N x ∩ N y).card.choose t) :
    ∃ T A B : Finset V, T.card = t ∧ A.card = s+1 ∧ u ≤ B.card ∧
      (∀ x ∈ A, T ⊆ N x) ∧ (∀ x ∈ B, T ⊆ N x ∧ A ⊆ N x) := by
  classical
  let S := (Finset.univ : Finset V).powersetCard t
  let W (T : Finset V) := Finset.univ.filter (fun x => T ⊆ N x)
  let M (T : Finset V) (x : V) := (N x).filter (fun y => T ⊆ N y)
  have hroot : (∑ T ∈ S, (W T).card) = ∑ x : V, (N x).card.choose t := by
    calc
      _ = ∑ x : V, (S.filter (fun T => T ⊆ N x)).card :=
        tripod_swap S Finset.univ (fun T x => T ⊆ N x)
      _ = _ := Finset.sum_congr rfl
        (fun x _ => tripod_subcount Finset.univ (N x) t (Finset.subset_univ _))
  have inter (T X Y : Finset V) : T ⊆ X ∩ Y ↔ T ⊆ X ∧ T ⊆ Y := by
    exact ⟨fun h => ⟨fun _ hz => (Finset.mem_inter.mp (h hz)).1,
      fun _ hz => (Finset.mem_inter.mp (h hz)).2⟩,
      fun ⟨h, k⟩ _ hz => Finset.mem_inter.mpr ⟨h hz, k hz⟩⟩
  have hper (x : V) :
      (∑ y ∈ N x, (N x ∩ N y).card.choose t) =
        ∑ T ∈ S, if T ⊆ N x then (M T x).card else 0 := by
    calc
      _ = ∑ y ∈ N x, (S.filter (fun T => T ⊆ N x ∩ N y)).card :=
        Finset.sum_congr rfl (fun y _ =>
          (tripod_subcount Finset.univ (N x ∩ N y) t (Finset.subset_univ _)).symm)
      _ = ∑ T ∈ S, ((N x).filter (fun y => T ⊆ N x ∩ N y)).card :=
        tripod_swap (N x) S (fun y T => T ⊆ N x ∩ N y)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro T _
        by_cases h : T ⊆ N x <;> simp [inter, h, M]
  have hmass : (∑ x : V, ∑ y ∈ N x, (N x ∩ N y).card.choose t) =
      ∑ T ∈ S, ∑ x ∈ W T, (M T x).card := by
    calc
      _ = ∑ x : V, ∑ T ∈ S, if T ⊆ N x then (M T x).card else 0 :=
        Finset.sum_congr rfl (fun x _ => hper x)
      _ = ∑ T ∈ S, ∑ x : V, if T ⊆ N x then (M T x).card else 0 := Finset.sum_comm
      _ = _ := by simp only [W, Finset.sum_filter]
  have hex : ∃ T ∈ S, a * (W T).card < ∑ x ∈ W T, (M T x).card := by
    by_contra hn
    apply (not_lt_of_ge ?_) hbooks
    rw [hmass, ← hroot, Finset.mul_sum]
    exact Finset.sum_le_sum (fun T hT => le_of_not_gt (fun h => hn ⟨T, hT, h⟩))
  obtain ⟨T, hT, hrich⟩ := hex
  have htc := (Finset.mem_powersetCard.mp hT).2
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have hW : (W T).card ≤ D := by
    apply le_trans (Finset.card_le_card (t := N z) ?_) (hD z)
    intro x hx
    exact hsym ((Finset.mem_filter.mp hx).2 hz)
  have hM (x : V) (_ : x ∈ W T) : M T x ⊆ W T := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
  have hc := (Nat.mul_le_mul_left (u-1) (Nat.choose_le_choose s hW)).trans_lt hkst
  obtain ⟨A, hA, hab⟩ := tripod_link (W T) (M T) hM a s u hrich hc
  obtain ⟨hAW, hac⟩ := Finset.mem_powersetCard.mp hA
  refine ⟨T, A, (W T).filter (fun x => A ⊆ M T x), htc, hac, hab,
    fun x hx => (Finset.mem_filter.mp (hAW hx)).2, ?_⟩
  intro x hx
  obtain ⟨hxW, hAM⟩ := Finset.mem_filter.mp hx
  exact ⟨(Finset.mem_filter.mp hxW).2,
    fun y hy => (Finset.mem_filter.mp (hAM hy)).1⟩



end Problem

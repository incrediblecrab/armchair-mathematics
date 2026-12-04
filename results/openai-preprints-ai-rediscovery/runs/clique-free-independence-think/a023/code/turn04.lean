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

namespace TemplateEdgeBudget

noncomputable def seedDarts {A : Type*} [Fintype A] (H : SimpleGraph A) :
    Finset (A × A) := by
  classical
  exact Finset.univ.filter (fun p => H.Adj p.1 p.2)

noncomputable def liveDarts {I V A : Type*} [Fintype A] (H : SimpleGraph A)
    (D : Finset (I × V × V)) (f : V → I → A) : Finset (I × V × V) := by
  classical
  exact D.filter (fun e => (f e.2.1 e.1, f e.2.2 e.1) ∈ seedDarts H)

set_option maxHeartbeats 800000 in
theorem sparse_assignment_budget
    {V I A : Type*} [Fintype V] [Fintype I] [Fintype A]
    [DecidableEq V] [DecidableEq I]
    (H : SimpleGraph A) (D : Finset (I × V × V))
    (hd : ∀ e ∈ D, e.2.1 ≠ e.2.2) :
    (∑ f : V → I → A, (liveDarts H D f).card) * (Fintype.card A)^2 =
        Fintype.card (V → I → A) * (D.card * (seedDarts H).card) ∧
    ∃ B : Finset (V → I → A), Fintype.card (V → I → A) ≤ 2 * B.card ∧
      ∀ f ∈ B, (liveDarts H D f).card * (Fintype.card A)^2 ≤
        2 * (D.card * (seedDarts H).card) := by
  classical
  let read (e : I × V × V) (f : V → I → A) : A × A :=
    (f e.2.1 e.1, f e.2.2 e.1)
  let fiber (e : I × V × V) : Finset (V → I → A) :=
    Finset.univ.filter (fun f => read e f ∈ seedDarts H)
  have count (e : I × V × V) (he : e ∈ D) :
      (fiber e).card * (Fintype.card A)^2 =
        Fintype.card (V → I → A) * (seedDarts H).card := by
    let put (f : V → I → A) (p : A × A) (z : V) (j : I) : A :=
      if j = e.1 then
        if z = e.2.1 then p.1 else if z = e.2.2 then p.2 else f z j
      else f z j
    have read_put (f : V → I → A) (p : A × A) : read e (put f p) = p := by
      apply Prod.ext <;> simp [read, put, (hd e he).symm]
    have restore (f : V → I → A) (p : A × A) : put (put f p) (read e f) = f := by
      funext z j
      by_cases hj : j = e.1
      · subst j
        by_cases hx : z = e.2.1
        · subst z
          simp [read, put]
        by_cases hy : z = e.2.2
        · subst z
          simp [read, put, hx]
        simp [put, hx, hy]
      · simp [put, hj]
    have mem (f : V → I → A) : f ∈ fiber e ↔ read e f ∈ seedDarts H := by
      simp [fiber]
    let exchange : (↥(fiber e) × (A × A)) ≃ ((V → I → A) × ↥(seedDarts H)) :=
      { toFun := fun w =>
          (put w.1.val w.2, ⟨read e w.1.val, (mem _).mp w.1.property⟩)
        invFun := fun w =>
          (⟨put w.1 w.2.val, (mem _).mpr (by simpa only [read_put] using w.2.property)⟩,
            read e w.1)
        left_inv := by
          rintro ⟨f,p⟩
          apply Prod.ext
          · apply Subtype.ext
            exact restore f.val p
          · exact read_put f.val p
        right_inv := by
          rintro ⟨f,p⟩
          apply Prod.ext
          · exact restore f p.val
          · apply Subtype.ext
            exact read_put f p.val }
    simpa [Fintype.card_prod, pow_two] using Fintype.card_congr exchange
  have swap : (∑ f : V → I → A, (liveDarts H D f).card) =
      ∑ e ∈ D, (fiber e).card := by
    change (∑ f : V → I → A, (D.filter (fun e => read e f ∈ seedDarts H)).card) = _
    first
    | simp only [fiber, Finset.card_filter]; rw [Finset.sum_comm]
    | simp only [fiber, Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
    | simp only [fiber, ← Finset.sum_boole]; rw [Finset.sum_comm]
  have moment : (∑ f : V → I → A, (liveDarts H D f).card) * (Fintype.card A)^2 =
      Fintype.card (V → I → A) * (D.card * (seedDarts H).card) := by
    rw [swap, Finset.sum_mul]
    calc
      _ = ∑ _e ∈ D, Fintype.card (V → I → A) * (seedDarts H).card :=
        Finset.sum_congr rfl count
      _ = _ := by simp [nsmul_eq_mul, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
  let M := D.card * (seedDarts H).card
  let cost (f : V → I → A) := (liveDarts H D f).card * (Fintype.card A)^2
  have total : (∑ f : V → I → A, cost f) = Fintype.card (V → I → A) * M := by
    simpa only [M, cost, Finset.sum_mul] using moment
  let B := (Finset.univ : Finset (V → I → A)).filter (fun f => cost f ≤ 2*M)
  refine ⟨moment, B, ?_, fun f hf => (Finset.mem_filter.mp hf).2⟩
  let bad := (Finset.univ : Finset (V → I → A)) \ B
  have sizes : B.card + bad.card = Fintype.card (V → I → A) := by
    have hb := Finset.card_le_card (Finset.subset_univ B)
    rw [Finset.card_univ] at hb
    have hbad : bad.card = Fintype.card (V → I → A) - B.card := by
      simp only [bad, Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]
    omega
  by_contra! hs
  have hbig : Fintype.card (V → I → A) ≤ 2 * bad.card := by omega
  have hpos : 0 < bad.card := by omega
  have low : bad.card * (2*M + 1) ≤ ∑ f ∈ bad, cost f := by
    calc
      _ = ∑ _f ∈ bad, (2*M + 1) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro f hf
        have hn : ¬ cost f ≤ 2*M := fun hh =>
          (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
        omega
  have upper : (∑ f ∈ bad, cost f) ≤ ∑ f : V → I → A, cost f := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad)
    intros
    exact Nat.zero_le _
  have bound := low.trans upper
  rw [total, Nat.mul_succ] at bound
  have other : Fintype.card (V → I → A) * M ≤ bad.card * (2*M) := by
    calc
      _ ≤ (2 * bad.card) * M := Nat.mul_le_mul_right M hbig
      _ = _ := by ac_rfl
  omega

end TemplateEdgeBudget



end Problem

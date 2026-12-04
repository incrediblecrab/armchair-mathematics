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

private noncomputable def blockerMean {L : Type*} [DecidableEq L] (q : L → ℝ) :
    List L → Finset L → (Finset L → ℝ) →ₗ[ℝ] ℝ
  | [], S => LinearMap.proj S
  | i :: l, S =>
      q i • blockerMean q l S + (1 - q i) • blockerMean q l (S.erase i)

private theorem blockerMean_hit {L : Type*} [DecidableEq L] (q : L → ℝ)
    (l : List L) (hl : l.Nodup) (S A : Finset L) :
    blockerMean q l S (fun X => if A ⊆ X then 1 else 0) =
      if A ⊆ S then ∏ i ∈ l.toFinset.filter (· ∈ A), q i else 0 := by
  classical
  induction l generalizing S with
  | nil => simp [blockerMean]
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.mp hl
    have hn : i ∉ l.toFinset.filter (· ∈ A) := by simp [hi]
    change q i * blockerMean q l S _ + (1 - q i) * blockerMean q l (S.erase i) _ = _
    rw [ih (S := S) hl', ih (S := S.erase i) hl']
    by_cases hs : A ⊆ S
    · by_cases ha : i ∈ A
      · have he : ¬ A ⊆ S.erase i := fun h => (Finset.mem_erase.mp (h ha)).1 rfl
        simp [hs, he, ha, Finset.filter_insert, hn]
      · have he : A ⊆ S.erase i := fun a ha' =>
          Finset.mem_erase.mpr ⟨fun e => ha (e ▸ ha'), hs ha'⟩
        simp [hs, he, ha, Finset.filter_insert] <;> ring
    · have he : ¬ A ⊆ S.erase i := fun h =>
        hs (fun a ha => (Finset.mem_erase.mp (h ha)).2)
      simp [hs, he]

private theorem blockerMean_witness {L : Type*} [DecidableEq L] (q : L → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (l : List L) (S : Finset L) (f : Finset L → ℝ) :
    ∃ X ⊆ S, blockerMean q l S f ≤ f X := by
  induction l generalizing S with
  | nil => exact ⟨S, fun _ h => h, le_rfl⟩
  | cons i l ih =>
    obtain ⟨X, hX, hx⟩ := ih S
    obtain ⟨Y, hY, hy⟩ := ih (S.erase i)
    by_cases h : blockerMean q l S f ≤ blockerMean q l (S.erase i) f
    · refine ⟨Y, fun _ ha => (Finset.mem_erase.mp (hY ha)).2, le_trans ?_ hy⟩
      change q i * _ + (1 - q i) * _ ≤ _
      nlinarith only [mul_nonneg (hq i).1 (sub_nonneg.mpr h)]
    · refine ⟨X, hX, le_trans ?_ hx⟩
      change q i * _ + (1 - q i) * _ ≤ _
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hq i).2) (sub_nonneg.mpr (le_of_not_ge h))]

private theorem blocker_hit_count {L J : Type*} [DecidableEq L]
    (Z : Finset J) (A : J → Finset L) (X : Finset L) :
    (∑ j ∈ Z, if A j ⊆ X then (1 : ℝ) else 0) =
      ((Z.filter (fun j => A j ⊆ X)).card : ℝ) := by
  rw [← Finset.sum_filter]
  simp

/-- Thin blocker labels, then delete one endpoint of every surviving bad pair.
For applications with `W` outside a maximum independent set `I`, including
all neighbors in `I` among each vertex's blockers ensures that an independent
subset of `U` can replace `I ∩ X`. -/
theorem blocker_thinning_repair {L V : Type*} [Fintype L] [DecidableEq L] [DecidableEq V]
    (I : Finset L) (W : Finset V) (B : V → Finset L)
    (bad good : Finset (V × V)) (q : L → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (w t : ℝ) (hw : 0 ≤ w) :
    ∃ (X : Finset L) (U : Finset V), U ⊆ W ∧ (∀ v ∈ U, B v ⊆ X) ∧
      (∀ e ∈ bad, e.1 ∈ U → e.2 ∉ U) ∧
      (∑ v ∈ W, ∏ i ∈ B v, q i) -
          (∑ e ∈ bad, ∏ i ∈ B e.1 ∪ B e.2, q i) -
          w * (∑ e ∈ good, ∏ i ∈ B e.1 ∪ B e.2, q i) - t * (∑ i ∈ I, q i) ≤
        (U.card : ℝ) - w * ((good.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)).card : ℝ) -
          t * ((I ∩ X).card : ℝ) := by
  classical
  let hit (A X : Finset L) : ℝ := if A ⊆ X then 1 else 0
  let pairs (E : Finset (V × V)) := ∑ e ∈ E, hit (B e.1 ∪ B e.2)
  let score : Finset L → ℝ :=
    (∑ v ∈ W, hit (B v)) - pairs bad - w • pairs good - t • (∑ i ∈ I, hit {i})
  let M := blockerMean q (Finset.univ : Finset L).toList Finset.univ
  have hm (A : Finset L) : M (hit A) = ∏ i ∈ A, q i := by
    have hh := blockerMean_hit q (Finset.univ : Finset L).toList
      (Finset.nodup_toList (Finset.univ : Finset L)) Finset.univ A
    have hf : (Finset.univ : Finset L).toList.toFinset.filter (· ∈ A) = A := by
      ext i
      simp
    rw [if_pos (Finset.subset_univ A), hf] at hh
    exact hh
  obtain ⟨X, _, hX⟩ := blockerMean_witness q hq (Finset.univ : Finset L).toList
    Finset.univ score
  change M score ≤ score X at hX
  have hav : M score = _ := show M score =
      (∑ v ∈ W, ∏ i ∈ B v, q i) - (∑ e ∈ bad, ∏ i ∈ B e.1 ∪ B e.2, q i) -
        w * (∑ e ∈ good, ∏ i ∈ B e.1 ∪ B e.2, q i) - t * (∑ i ∈ I, q i) by
    simp [score, pairs, map_sum, hm, smul_eq_mul]
  let S := W.filter (fun v => B v ⊆ X)
  let live (E : Finset (V × V)) := E.filter (fun e => B e.1 ∪ B e.2 ⊆ X)
  let K := (live bad).image Prod.fst
  let U := S \ K
  have hS (v : V) (hv : v ∈ U) : v ∈ W ∧ B v ⊆ X :=
    Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1
  refine ⟨X, U, fun v hv => (hS v hv).1, fun v hv => (hS v hv).2, ?_, ?_⟩
  · intro e he h₁ h₂
    exact (Finset.mem_sdiff.mp h₁).2 (Finset.mem_image.mpr
      ⟨e, Finset.mem_filter.mpr ⟨he, Finset.union_subset (hS _ h₁).2 (hS _ h₂).2⟩, rfl⟩)
  · have hI : I.filter (fun i => ({i} : Finset L) ⊆ X) = I ∩ X := by
      ext a
      simp
    have heval : score X = (S.card : ℝ) - ((live bad).card : ℝ) -
        w * ((live good).card : ℝ) - t * ((I ∩ X).card : ℝ) := by
      simp only [score, pairs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, hit, S, live]
      rw [blocker_hit_count W B X,
        blocker_hit_count bad (fun e => B e.1 ∪ B e.2) X,
        blocker_hit_count good (fun e => B e.1 ∪ B e.2) X,
        blocker_hit_count I (fun i => {i}) X, hI]
    have hsize : S.card ≤ U.card + (live bad).card :=
      calc
        S.card = U.card + (S ∩ K).card := (Finset.card_sdiff_add_card_inter S K).symm
        _ ≤ _ := Nat.add_le_add_left
          ((Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le) _
    have hedge : (good.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)).card ≤ (live good).card := by
      apply Finset.card_le_card
      intro e he
      obtain ⟨hg, h₁, h₂⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hg, Finset.union_subset (hS _ h₁).2 (hS _ h₂).2⟩
    rw [hav, heval] at hX
    have h₁ : (S.card : ℝ) ≤ (U.card : ℝ) + ((live bad).card : ℝ) := by exact_mod_cast hsize
    have h₂ : ((good.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)).card : ℝ) ≤
        ((live good).card : ℝ) := by exact_mod_cast hedge
    linarith only [hX, h₁, mul_le_mul_of_nonneg_left h₂ hw]



end Problem

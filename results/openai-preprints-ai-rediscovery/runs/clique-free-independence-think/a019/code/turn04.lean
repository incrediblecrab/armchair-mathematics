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

open Classical in
theorem ramsey_core_degree_window
    {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (t : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    let E := Finset.univ.filter (fun C : Finset V =>
      C.card = 2 ∧ G.IsClique (C : Set V))
    let score (R : Finset V) :=
      (R.card : ℝ) - w * ((E.filter (fun C => C ⊆ R)).card : ℝ)
    ∃ U ⊆ S, ∃ I ⊆ S,
      G.IsIndepSet (I : Set V) ∧
      (∀ i ∈ I, ∀ u ∈ U, i ≠ u ∧ ¬ G.Adj i u) ∧
      (∀ u ∈ U, t ≤ (U.filter (G.Adj u)).card ∧
        w * ((U.filter (G.Adj u)).card : ℝ) ≤ 1) ∧
      score S ≤ score U + (t : ℝ) * I.card := by
  classical
  let E := Finset.univ.filter (fun C : Finset V =>
    C.card = 2 ∧ G.IsClique (C : Set V))
  let edges (R : Finset V) := E.filter (fun C => C ⊆ R)
  let N (R : Finset V) (v : V) := R.filter (G.Adj v)
  let score (R : Finset V) := (R.card : ℝ) - w * ((edges R).card : ℝ)
  have emono {R T : Finset V} (h : R ⊆ T) : edges R ⊆ edges T := by
    intro C hc
    obtain ⟨he, hR⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨he, fun _ hx => h (hR hx)⟩
  have lost (R : Finset V) (v : V) (hv : v ∈ R) :
      (N R v).card + (edges (R.erase v)).card ≤ (edges R).card := by
    let f (x : V) : Finset V := {v, x}
    have hinj : Set.InjOn f (↑(N R v) : Set V) := by
      intro x hx y _ hxy
      have hm : x ∈ f y := hxy ▸ (by simp [f] : x ∈ f x)
      have hne : x ≠ v := (Finset.mem_filter.mp hx).2.ne.symm
      simpa [f, hne] using hm
    have hsub : (N R v).image f ⊆ edges R \ edges (R.erase v) := by
      intro C hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hxR, hadj⟩ := Finset.mem_filter.mp hx
      have hpair : f x ⊆ R := by
        intro a ha
        change a ∈ ({v, x} : Finset V) at ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hv
        · exact hxR
      have hcl : G.IsClique (↑(f x) : Set V) := by
        intro a ha b hb hne
        change a ∈ ({v, x} : Finset V) at ha
        change b ∈ ({v, x} : Finset V) at hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hne rfl).elim
        · exact hadj
        · exact hadj.symm
        · exact (hne rfl).elim
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨?_, hpair⟩, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp [f, hadj.ne], hcl⟩
      · intro he
        have hs : f x ⊆ R.erase v := (Finset.mem_filter.mp he).2
        exact (Finset.mem_erase.mp (hs (by simp [f] : v ∈ f x))).1 rfl
    have hes : edges (R.erase v) ⊆ edges R :=
      emono (fun _ hx => (Finset.mem_erase.mp hx).2)
    have hcard : ((N R v).image f).card = (N R v).card := by
      exact Finset.card_image_of_injOn hinj
    have h := Finset.card_le_card hsub
    rw [hcard, Finset.card_sdiff_of_subset hes] at h
    have := Finset.card_le_card hes
    omega
  have run (n : ℕ) : ∀ R : Finset V, R.card = n →
      ∃ U ⊆ R, ∃ I ⊆ R,
        G.IsIndepSet (I : Set V) ∧
        (∀ i ∈ I, ∀ u ∈ U, i ≠ u ∧ ¬ G.Adj i u) ∧
        (∀ u ∈ U, t ≤ (N U u).card ∧ w * ((N U u).card : ℝ) ≤ 1) ∧
        score R ≤ score U + (t : ℝ) * I.card := by
    induction n using Nat.strong_induction_on
    rename_i n ih
    intro R hn
    by_cases high : ∃ v ∈ R, 1 < w * ((N R v).card : ℝ)
    · obtain ⟨v, hv, hh⟩ := high
      have hs : (R.erase v).card + 1 = R.card := by
        have hp := Finset.card_pos.mpr ⟨v, hv⟩
        have he := Finset.card_erase_of_mem hv
        omega
      obtain ⟨U, hu, I, hi, hind, hsep, hwin, hsc⟩ :=
        ih (R.erase v).card (by omega) (R.erase v) rfl
      refine ⟨U, fun _ hx => (Finset.mem_erase.mp (hu hx)).2,
        I, fun _ hx => (Finset.mem_erase.mp (hi hx)).2,
        hind, hsep, hwin, le_trans ?_ hsc⟩
      have hd : ((N R v).card : ℝ) + ((edges (R.erase v)).card : ℝ) ≤
          ((edges R).card : ℝ) := by exact_mod_cast lost R v hv
      have hs' : ((R.erase v).card : ℝ) + 1 = (R.card : ℝ) := by exact_mod_cast hs
      dsimp only [score]
      nlinarith only [mul_le_mul_of_nonneg_left hd hw, hs', hh]
    by_cases low : ∃ v ∈ R, (N R v).card < t
    · obtain ⟨v, hv, hl⟩ := low
      let B := insert v (N R v)
      let T := R \ B
      have hvN : v ∉ N R v := fun h => (Finset.mem_filter.mp h).2.ne rfl
      have hB : B ⊆ R := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hv
        · exact (Finset.mem_filter.mp hx).1
      have hBc : B.card = (N R v).card + 1 := by simp [B, hvN]
      have hT : T.card + B.card = R.card := by
        dsimp only [T]
        rw [Finset.card_sdiff_of_subset hB]
        have := Finset.card_le_card hB
        omega
      obtain ⟨U, hu, I, hi, hind, hsep, hwin, hsc⟩ :=
        ih T.card (by omega) T rfl
      have hTR : T ⊆ R := fun _ hx => (Finset.mem_sdiff.mp hx).1
      have fresh {y : V} (hy : y ∈ T) : v ≠ y ∧ ¬ G.Adj v y := by
        obtain ⟨hyR, hyB⟩ := Finset.mem_sdiff.mp hy
        constructor
        · rintro rfl
          exact hyB (Finset.mem_insert_self _ _)
        · exact fun h => hyB (Finset.mem_insert.mpr
            (Or.inr (Finset.mem_filter.mpr ⟨hyR, h⟩)))
      have hvi : v ∉ I := fun h => (fresh (hi h)).1 rfl
      refine ⟨U, fun _ hx => hTR (hu hx), insert v I, ?_, ?_, ?_, hwin, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hv
        · exact hTR (hi hx)
      · intro a ha b hb hab
        change a ∈ insert v I at ha
        change b ∈ insert v I at hb
        rcases Finset.mem_insert.mp ha with hav | haI
        · rcases Finset.mem_insert.mp hb with hbv | hbI
          · exact (hab (hav.trans hbv.symm)).elim
          · rw [hav]
            exact (fresh (hi hbI)).2
        · rcases Finset.mem_insert.mp hb with hbv | hbI
          · rw [hbv]
            exact fun h => (fresh (hi haI)).2 h.symm
          · exact hind haI hbI hab
      · intro i hi' u hu'
        rcases Finset.mem_insert.mp hi' with rfl | hi'
        · exact fresh (hu hu')
        · exact hsep i hi' u hu'
      · have hc : (R.card : ℝ) ≤ (T.card : ℝ) + (t : ℝ) := by
          exact_mod_cast (show R.card ≤ T.card + t by omega)
        have he : ((edges T).card : ℝ) ≤ ((edges R).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (emono hTR)
        have hsize : ((insert v I).card : ℝ) = (I.card : ℝ) + 1 := by simp [hvi]
        dsimp only [score] at hsc ⊢
        rw [hsize]
        nlinarith only [hsc, hc, mul_le_mul_of_nonneg_left he hw]
    · refine ⟨R, fun _ hx => hx, ∅, Finset.empty_subset _, ?_, ?_, ?_, ?_⟩
      · intro a ha
        change a ∈ (∅ : Finset V) at ha
        simp at ha
      · simp
      · intro u hu
        exact ⟨le_of_not_gt (fun h => low ⟨u, hu, h⟩),
          le_of_not_gt (fun h => high ⟨u, hu, h⟩)⟩
      · simp
  exact run S.card S rfl



end Problem

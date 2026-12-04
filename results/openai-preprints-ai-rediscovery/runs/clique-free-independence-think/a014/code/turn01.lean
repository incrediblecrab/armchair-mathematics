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

/-- A simultaneous weighted cover at every coverage threshold. In a link, take
`book` to enumerate its independent sets and `w` to be the neighbor occupation
weights. Every independent set then has weight at most `(j+1)/(L+1)` times
the total on vertices covered at most `j` times. In a triangle-free link this
applies, in particular, to every neighborhood in the link. -/
theorem balanced_link_cover {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [Nonempty A] (book : A → Finset V)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (L : ℕ) :
    ∃ b : Fin L → A, ∀ a : A,
      (∑ v ∈ book a, ((L : ℝ) + 1) * w v /
        (((Finset.univ.filter (fun i : Fin L => v ∈ book (b i))).card : ℝ) + 1))
        ≤ ∑ v, w v := by
  classical
  let hits (b : Fin L → A) (v : V) : Finset (Fin L) :=
    Finset.univ.filter (fun i => v ∈ book (b i))
  let H : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) 0
    (fun k x => x + 1 / ((k : ℝ) + 1))
  have step (k : ℕ) : H (k + 1) = H k + 1 / ((k : ℝ) + 1) := rfl
  let score (b : Fin L → A) := ∑ v, w v * H (hits b v).card
  obtain ⟨b, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin L → A)) score Finset.univ_nonempty
  refine ⟨b, fun a => ?_⟩
  let sw (i : Fin L) := Function.update b i a
  let gain (v : V) (i : Fin L) := H (hits (sw i) v).card - H (hits b v).card
  have change_hits (i : Fin L) (v : V) :
      hits (sw i) v = if v ∈ book a then insert i (hits b v)
        else (hits b v).erase i := by
    ext j
    by_cases hj : j = i
    · subst j
      by_cases hv : v ∈ book a <;> simp [hits, sw, hv]
    · by_cases hv : v ∈ book a <;> simp [hits, sw, Function.update, hj, hv]
  have mask (T : Finset (Fin L)) (x : ℝ) :
      (∑ i : Fin L, if i ∈ T then x else 0) = (T.card : ℝ) * x := by
    have he : Finset.univ.filter (fun i : Fin L => i ∈ T) = T := by ext; simp
    rw [← Finset.sum_filter, he]
    simp [nsmul_eq_mul]
  have point (v : V) :
      (if v ∈ book a then ((L : ℝ) + 1) / (((hits b v).card : ℝ) + 1) else 0)
        ≤ 1 + ∑ i, gain v i := by
    let T := hits b v
    by_cases hv : v ∈ book a
    · rw [if_pos hv]
      let t := 1 / ((T.card : ℝ) + 1)
      have hg (i : Fin L) : gain v i = t - (if i ∈ T then t else 0) := by
        dsimp only [gain, t, T]
        rw [change_hits, if_pos hv]
        by_cases hi : i ∈ hits b v <;> simp [hi, step] <;> ring
      simp_rw [hg]
      rw [Finset.sum_sub_distrib, mask]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change ((L : ℝ) + 1) / ((T.card : ℝ) + 1) ≤
        1 + ((L : ℝ) * t - (T.card : ℝ) * t)
      dsimp only [t]
      have hp : (0 : ℝ) < (T.card : ℝ) + 1 := by positivity
      apply le_of_eq
      field_simp [ne_of_gt hp] <;> ring
    · rw [if_neg hv]
      have hg (i : Fin L) :
          gain v i = if i ∈ T then -(1 / (T.card : ℝ)) else 0 := by
        dsimp only [gain, T]
        rw [change_hits, if_neg hv]
        by_cases hi : i ∈ hits b v
        · rw [if_pos hi]
          have he : ((hits b v).erase i).card + 1 = (hits b v).card := by
            have := Finset.card_erase_of_mem hi
            have := Finset.card_pos.mpr ⟨i, hi⟩
            omega
          have hr : (((hits b v).erase i).card : ℝ) + 1 =
              ((hits b v).card : ℝ) := by exact_mod_cast he
          have hs := step ((hits b v).erase i).card
          rw [he, hr] at hs
          linarith
        · simp [hi]
      simp_rw [hg]
      rw [mask]
      by_cases hz : (T.card : ℝ) = 0 <;> simp [hz, one_div, mul_neg]
  have no_gain (i : Fin L) : (∑ v, w v * gain v i) ≤ 0 := by
    have hi := hmax (sw i) (Finset.mem_univ _)
    simpa only [gain, mul_sub, Finset.sum_sub_distrib, sub_nonpos, score] using hi
  calc
    _ = ∑ v : V, w v *
          (if v ∈ book a then ((L : ℝ) + 1) / (((hits b v).card : ℝ) + 1)
           else 0) := by
      simp only [mul_ite, mul_zero]
      have he : Finset.univ.filter (fun v : V => v ∈ book a) = book a := by
        ext; simp
      rw [← Finset.sum_filter, he]
      apply Finset.sum_congr rfl
      intro v _
      dsimp only [hits]
      ring
    _ ≤ ∑ v, w v * (1 + ∑ i, gain v i) :=
      Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (point v) (hw v))
    _ = (∑ v, w v) + ∑ i, ∑ v, w v * gain v i := by
      simp only [mul_add, mul_one, Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    _ ≤ _ := by
      have hn : (∑ i, ∑ v, w v * gain v i) ≤ 0 :=
        Finset.sum_nonpos (fun i _ => no_gain i)
      linarith



end Problem

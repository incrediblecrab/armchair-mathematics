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

/-- In a K₄-free link at `x`, the common neighbors of `x` and each blocker
`b ∈ N(x)` form an independent slice `C b`. Index by configurations outside
the heavy-overlap vertices. In fiber `i`, let `H i` be the available heavy
vertices and `F i` their independent subsets. If each available vertex lies
in at least a `1/q` fraction of the slices, deleting the heavy vertices costs
at most a squared occupancy moment: for a uniform full configuration with
heavy part `S`, `(E t^|S|)^2 ≤ Pr(S = ∅)`. The slices need not be disjoint,
and no restriction is imposed on edges between different slices. -/
theorem heavy_overlap_partition_moment
    {ι κ V : Type*} [DecidableEq V]
    (U : Finset ι) (B : Finset κ) (H : ι → Finset V)
    (C : κ → Finset V) (F : ι → Finset (Finset V))
    (q : ℕ) (hB : B.Nonempty)
    (hout : ∀ i ∈ U, F i ⊆ (H i).powerset)
    (hin : ∀ i ∈ U, ∀ b ∈ B, (H i ∩ C b).powerset ⊆ F i)
    (hcover : ∀ i ∈ U, ∀ v ∈ H i,
      B.card ≤ q * (B.filter (fun b => v ∈ C b)).card)
    (t : ℝ) (ht : 0 ≤ t) (htq : (1 + t) ^ (2 * q) ≤ 2) :
    (∑ i ∈ U, ∑ S ∈ F i, t ^ S.card) ^ 2 ≤
      (U.card : ℝ) * ∑ i ∈ U, ((F i).card : ℝ) := by
  classical
  have large_slice (i : ι) (hi : i ∈ U) :
      ∃ b ∈ B, (H i).card ≤ q * (H i ∩ C b).card := by
    have count :
        (∑ v ∈ H i, (B.filter (fun b => v ∈ C b)).card) =
          ∑ b ∈ B, (H i ∩ C b).card := by
      calc
        _ = ∑ v ∈ H i, ∑ b ∈ B, if v ∈ C b then (1 : ℕ) else 0 := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [← Finset.sum_filter] <;> simp
        _ = ∑ b ∈ B, ∑ v ∈ H i, if v ∈ C b then (1 : ℕ) else 0 := by
          rw [Finset.sum_comm]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro b hb
          have he : (H i).filter (fun v => v ∈ C b) = H i ∩ C b := by
            ext v
            simp
          rw [← Finset.sum_filter, ← he] <;> simp
    have hm : (H i).card * B.card ≤ q * ∑ b ∈ B, (H i ∩ C b).card := by
      rw [← count, Finset.mul_sum]
      simpa using (Finset.sum_le_sum (fun v hv => hcover i hi v hv))
    by_contra! h
    apply not_lt_of_ge hm
    calc
      _ = ∑ b ∈ B, q * (H i ∩ C b).card := by rw [Finset.mul_sum]
      _ < ∑ _b ∈ B, (H i).card :=
        Finset.sum_lt_sum_of_nonempty hB (fun b hb => h b hb)
      _ = _ := by simp [Nat.mul_comm]
  let w (i : ι) : ℝ := ∑ S ∈ F i, t ^ S.card
  have fiber (i : ι) (hi : i ∈ U) : (w i) ^ 2 ≤ ((F i).card : ℝ) := by
    obtain ⟨b, hb, hsize⟩ := large_slice i hi
    have hw : w i ≤ (1 + t) ^ (H i).card := by
      calc
        _ ≤ ∑ S ∈ (H i).powerset, t ^ S.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (hout i hi)
            (fun S _ _ => pow_nonneg ht _)
        _ = ∑ S ∈ (H i).powerset, ∏ _v ∈ S, t := by simp
        _ = ∏ _v ∈ H i, (1 + t) := by
          symm
          first | exact Finset.prod_one_add _ _ | rw [Finset.prod_one_add]
        _ = _ := by simp
    have hw0 : 0 ≤ w i := Finset.sum_nonneg (fun S _ => pow_nonneg ht _)
    have hc := Finset.card_le_card (hin i hi b hb)
    rw [Finset.card_powerset] at hc
    calc
      (w i) ^ 2 ≤ ((1 + t) ^ (H i).card) ^ 2 := pow_le_pow_left₀ hw0 hw _
      _ = (1 + t) ^ (2 * (H i).card) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (1 + t) ^ (2 * (q * (H i ∩ C b).card)) :=
        pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left 2 hsize)
      _ = ((1 + t) ^ (2 * q)) ^ (H i ∩ C b).card := by
        rw [← pow_mul, Nat.mul_assoc]
      _ ≤ (2 : ℝ) ^ (H i ∩ C b).card :=
        pow_le_pow_left₀ (by positivity) htq _
      _ ≤ _ := by exact_mod_cast hc
  change (∑ i ∈ U, w i) ^ 2 ≤ _
  calc
    _ ≤ (∑ _i ∈ U, (1 : ℝ) ^ 2) * ∑ i ∈ U, (w i) ^ 2 := by
      simpa only [one_mul] using
        (Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) w)
    _ = (U.card : ℝ) * ∑ i ∈ U, (w i) ^ 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fiber) (by positivity)



end Problem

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

noncomputable def overlapConfigs {V : Type*} (G : SimpleGraph V) (W : Finset V) :
    Finset (Finset V) := by
  classical
  exact W.powerset.filter (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)

/-- A weighted deletion bound for actual independent sets, allowing a different
overlap weight at every vertex. The certificate is hereditary: each `A ⊆ H`
must contain an independent set of size at least four times its total weight.
In a K₄-free link, one can obtain such a certificate by averaging independent
common-neighbor slices. Taking `W` outside an occupied page's closed neighborhood
allows the bound to be used under the occupied-page law. -/
theorem weighted_blocker_deletion
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (W H : Finset V)
    (hHW : H ⊆ W) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hcap : ∀ A ⊆ H, ∃ J ∈ overlapConfigs G A,
      4 * (∑ v ∈ A, w v) ≤ (J.card : ℝ)) :
    (∑ S ∈ overlapConfigs G W, ∏ v ∈ S ∩ H, w v) ^ 2 ≤
      ((overlapConfigs G (W \ H)).card : ℝ) * ((overlapConfigs G W).card : ℝ) := by
  classical
  have mem {S A : Finset V} : S ∈ overlapConfigs G A ↔
      S ⊆ A ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
    simp only [overlapConfigs, Finset.mem_filter, Finset.mem_powerset]
  let A (R : Finset V) := H.filter (fun v => ∀ u ∈ R, ¬ G.Adj u v)
  have assemble (S : Finset V) : (S \ H) ∪ (S ∩ H) = S := by
    ext v
    by_cases h : v ∈ H <;> simp [h]
  have splitWeight (f : Finset V → ℝ) :
      (∑ S ∈ overlapConfigs G W, f (S ∩ H)) =
        ∑ R ∈ overlapConfigs G (W \ H), ∑ T ∈ overlapConfigs G (A R), f T := by
    calc
      _ = ∑ p ∈ (overlapConfigs G (W \ H)).sigma (fun R => overlapConfigs G (A R)),
          f p.2 := by
        refine Finset.sum_bij
          (fun S _ => (⟨S \ H, S ∩ H⟩ : Sigma (fun _ : Finset V => Finset V)))
          ?_ ?_ ?_ ?_
        · intro S hS
          obtain ⟨hSW, hi⟩ := mem.mp hS
          apply Finset.mem_sigma.mpr
          constructor
          · apply mem.mpr
            constructor
            · intro v hv
              obtain ⟨hvS, hvH⟩ := Finset.mem_sdiff.mp hv
              exact Finset.mem_sdiff.mpr ⟨hSW hvS, hvH⟩
            · intro u hu v hv
              exact hi u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1
          · apply mem.mpr
            constructor
            · intro v hv
              obtain ⟨hvS, hvH⟩ := Finset.mem_inter.mp hv
              exact Finset.mem_filter.mpr ⟨hvH, fun u hu =>
                hi u (Finset.mem_sdiff.mp hu).1 v hvS⟩
            · intro u hu v hv
              exact hi u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
        · intro S _ T _ he
          have h := congrArg
            (fun p : Sigma (fun _ : Finset V => Finset V) => p.1 ∪ p.2) he
          simpa only [assemble] using h
        · rintro ⟨R, T⟩ hp
          obtain ⟨hR, hT⟩ := Finset.mem_sigma.mp hp
          obtain ⟨hrs, hri⟩ := mem.mp hR
          obtain ⟨hts, hti⟩ := mem.mp hT
          have rout (v) (hv : v ∈ R) : v ∈ W ∧ v ∉ H :=
            Finset.mem_sdiff.mp (hrs hv)
          have tin (v) (hv : v ∈ T) : v ∈ H ∧ ∀ u ∈ R, ¬ G.Adj u v :=
            Finset.mem_filter.mp (hts hv)
          have parts : (R ∪ T) \ H = R ∧ (R ∪ T) ∩ H = T := by
            constructor <;> ext v <;>
              simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] <;>
              have hr := rout v <;> have ht := tin v <;> tauto
          refine ⟨R ∪ T, mem.mpr ⟨?_, ?_⟩, ?_⟩
          · intro v hv
            rcases Finset.mem_union.mp hv with hv | hv
            · exact (rout v hv).1
            · exact hHW (tin v hv).1
          · intro u hu v hv
            rcases Finset.mem_union.mp hu with hu | hu <;>
              rcases Finset.mem_union.mp hv with hv | hv
            · exact hri u hu v hv
            · exact (tin v hv).2 u hu
            · exact fun e => (tin u hu).2 v hv e.symm
            · exact hti u hu v hv
          · change (⟨(R ∪ T) \ H, (R ∪ T) ∩ H⟩ :
                Sigma (fun _ : Finset V => Finset V)) = ⟨R, T⟩
            rw [parts.1, parts.2]
        · intro S hS
          rfl
      _ = _ := by first | rw [Finset.sum_sigma] | rw [Finset.sum_sigma']
  let z (R : Finset V) : ℝ := ∑ T ∈ overlapConfigs G (A R), ∏ v ∈ T, w v
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0 : ℝ) < 2))
    rw [Real.log_inv] at h
    linarith
  have fiber (R : Finset V) : (z R)^2 ≤ ((overlapConfigs G (A R)).card : ℝ) := by
    obtain ⟨J, hJ, hsize⟩ := hcap (A R) (fun _ hv => (Finset.mem_filter.mp hv).1)
    obtain ⟨hsub, hInd⟩ := mem.mp hJ
    have hjp : J.powerset ⊆ overlapConfigs G (A R) := by
      intro T hT
      have ht := Finset.mem_powerset.mp hT
      exact mem.mpr ⟨ht.trans hsub, fun u hu v hv => hInd u (ht hu) v (ht hv)⟩
    have hc := Finset.card_le_card hjp
    rw [Finset.card_powerset] at hc
    have hz : z R ≤ Real.exp (∑ v ∈ A R, w v) := by
      calc
        _ ≤ ∑ T ∈ (A R).powerset, ∏ v ∈ T, w v :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun _ hT => Finset.mem_powerset.mpr (mem.mp hT).1)
            (fun T _ _ => Finset.prod_nonneg (fun v _ => hw v))
        _ = ∏ v ∈ A R, (1 + w v) := by rw [Finset.prod_one_add]
        _ ≤ ∏ v ∈ A R, Real.exp (w v) :=
          Finset.prod_le_prod (fun v _ => by linarith [hw v])
            (fun v _ => by simpa only [add_comm] using Real.add_one_le_exp (w v))
        _ = _ := by rw [Real.exp_sum]
    have hz0 : 0 ≤ z R :=
      Finset.sum_nonneg (fun T _ => Finset.prod_nonneg (fun v _ => hw v))
    calc
      (z R)^2 ≤ (Real.exp (∑ v ∈ A R, w v))^2 := pow_le_pow_left₀ hz0 hz _
      _ = Real.exp ((∑ v ∈ A R, w v) + ∑ v ∈ A R, w v) := by
        rw [Real.exp_add, pow_two]
      _ ≤ Real.exp ((J.card : ℝ) * Real.log 2) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) J.card)
        linarith
      _ = (2 : ℝ)^J.card := by rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ _ := by exact_mod_cast hc
  have mass := splitWeight (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at mass
  rw [splitWeight (fun T => ∏ v ∈ T, w v), mass]
  change (∑ R ∈ overlapConfigs G (W \ H), z R)^2 ≤ _
  calc
    _ ≤ (∑ _R ∈ overlapConfigs G (W \ H), (1 : ℝ)^2) *
          ∑ R ∈ overlapConfigs G (W \ H), (z R)^2 := by
      simpa only [one_mul] using
        Finset.sum_mul_sq_le_sq_mul_sq (overlapConfigs G (W \ H)) (fun _ => (1 : ℝ)) z
    _ = ((overlapConfigs G (W \ H)).card : ℝ) *
          ∑ R ∈ overlapConfigs G (W \ H), (z R)^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun R _ => fiber R)) (by positivity)



end Problem

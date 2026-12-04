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

noncomputable def spineConfigs {V : Type*} (G : SimpleGraph V) (W : Finset V) :
    Finset (Finset V) := by
  classical
  exact W.powerset.filter (fun S => ∀ y ∈ S, ∀ z ∈ S, ¬ G.Adj y z)

/-- Take `W` outside an occupied page's closed neighborhood and `B` to be
the possible mates of endpoint `u`. The mate distribution `π` need not be
uniform. If singleton-page configurations have relative frequency `δ`, then
the fraction of configurations with blocker score at least `τ` is at most
`sqrt δ / τ`. In particular, if there are at most `k` other blockers and
each meets mates of mass at least `1/q`, the score is at least `(4*q)⁻¹^k`. -/
theorem occupied_page_spine_overlap_tail
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4 : G.CliqueFree 4) (u : V) (W B : Finset V)
    (hB : B.Nonempty) (hub : ∀ b ∈ B, G.Adj u b)
    (π : V → ℝ) (hp : ∀ b ∈ B, 0 ≤ π b) (hmass : ∑ b ∈ B, π b = 1)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    let H := W.filter (G.Adj u)
    let w := fun y : V => (∑ b ∈ B, if G.Adj b y then π b else 0) / 4
    let score := fun S : Finset V => ∏ y ∈ S ∩ H, w y
    (τ * (((spineConfigs G W).filter (fun S => τ ≤ score S)).card : ℝ)) ^ 2 ≤
      ((spineConfigs G (W \ H)).card : ℝ) * ((spineConfigs G W).card : ℝ) := by
  classical
  let H := W.filter (G.Adj u)
  let w := fun y : V => (∑ b ∈ B, if G.Adj b y then π b else 0) / 4
  let score := fun S : Finset V => ∏ y ∈ S ∩ H, w y
  have hw (y : V) : 0 ≤ w y := by
    apply div_nonneg _ (by norm_num)
    exact Finset.sum_nonneg fun b hb => by
      split <;> first | exact hp b hb | exact le_rfl
  have mem {S A : Finset V} : S ∈ spineConfigs G A ↔
      S ⊆ A ∧ ∀ y ∈ S, ∀ z ∈ S, ¬ G.Adj y z := by
    simp only [spineConfigs, Finset.mem_filter, Finset.mem_powerset]
  have noFour {b y z : V} (hub' : G.Adj u b) (huy : G.Adj u y) (huz : G.Adj u z)
      (hby : G.Adj b y) (hbz : G.Adj b z) : ¬ G.Adj y z := by
    intro hyz
    let T : Finset V := {u, b, y, z}
    have hn : G.IsNClique 4 T := by
      constructor
      · intro i hi j hj hij
        change i ∈ T at hi
        change j ∈ T at hj
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with e | e | e | e <;> subst i <;>
          rcases hj with e | e | e | e <;> subst j <;>
          first | exact (hij rfl).elim | assumption | exact G.symm (by assumption)
      · simp [T, hub'.ne, huy.ne, huz.ne, hby.ne, hbz.ne, hyz.ne]
    exact h4 T hn
  have cap (A : Finset V) (hA : A ⊆ H) :
      ∃ J ∈ spineConfigs G A, 4 * (∑ y ∈ A, w y) ≤ (J.card : ℝ) := by
    let J := fun b : V => A.filter (G.Adj b)
    obtain ⟨b, hb, hbest⟩ := Finset.exists_max_image B (fun j => (J j).card) hB
    refine ⟨J b, mem.mpr ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
    · intro y hy z hz
      obtain ⟨hyA, hby⟩ := Finset.mem_filter.mp hy
      obtain ⟨hzA, hbz⟩ := Finset.mem_filter.mp hz
      exact noFour (hub b hb) (Finset.mem_filter.mp (hA hyA)).2
        (Finset.mem_filter.mp (hA hzA)).2 hby hbz
    · calc
        4 * (∑ y ∈ A, w y) = ∑ y ∈ A, ∑ j ∈ B, if G.Adj j y then π j else 0 := by
          dsimp only [w]
          rw [← Finset.sum_div]
          ring
        _ = ∑ j ∈ B, ∑ y ∈ A, if G.Adj j y then π j else 0 := by
          rw [Finset.sum_comm]
        _ = ∑ j ∈ B, ((J j).card : ℝ) * π j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [← Finset.sum_filter]
          simp [J]
        _ ≤ ∑ j ∈ B, ((J b).card : ℝ) * π j := by
          apply Finset.sum_le_sum
          intro j hj
          apply mul_le_mul_of_nonneg_right _ (hp j hj)
          exact_mod_cast hbest j hj
        _ = _ := by rw [← Finset.mul_sum, hmass, mul_one]
  let A (R : Finset V) := H.filter (fun y => ∀ z ∈ R, ¬ G.Adj z y)
  have assemble (S : Finset V) : (S \ H) ∪ (S ∩ H) = S := by
    ext y
    by_cases h : y ∈ H <;> simp [h]
  have splitWeight (f : Finset V → ℝ) :
      (∑ S ∈ spineConfigs G W, f (S ∩ H)) =
        ∑ R ∈ spineConfigs G (W \ H), ∑ T ∈ spineConfigs G (A R), f T := by
    calc
      _ = ∑ p ∈ (spineConfigs G (W \ H)).sigma (fun R => spineConfigs G (A R)),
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
            · intro v hv y hy
              exact hi v (Finset.mem_sdiff.mp hv).1 y (Finset.mem_sdiff.mp hy).1
          · apply mem.mpr
            constructor
            · intro v hv
              obtain ⟨hvS, hvH⟩ := Finset.mem_inter.mp hv
              exact Finset.mem_filter.mpr ⟨hvH, fun y hy =>
                hi y (Finset.mem_sdiff.mp hy).1 v hvS⟩
            · intro v hv y hy
              exact hi v (Finset.mem_inter.mp hv).1 y (Finset.mem_inter.mp hy).1
        · intro S _ T _ he
          have h := congrArg
            (fun p : Sigma (fun _ : Finset V => Finset V) => p.1 ∪ p.2) he
          simpa only [assemble] using h
        · rintro ⟨R, T⟩ hp'
          obtain ⟨hR, hT⟩ := Finset.mem_sigma.mp hp'
          obtain ⟨hrs, hri⟩ := mem.mp hR
          obtain ⟨hts, hti⟩ := mem.mp hT
          have rout (v) (hv : v ∈ R) : v ∈ W ∧ v ∉ H :=
            Finset.mem_sdiff.mp (hrs hv)
          have tin (v) (hv : v ∈ T) : v ∈ H ∧ ∀ y ∈ R, ¬ G.Adj y v :=
            Finset.mem_filter.mp (hts hv)
          have parts : (R ∪ T) \ H = R ∧ (R ∪ T) ∩ H = T := by
            constructor <;> ext v <;>
              simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] <;>
              have hr := rout v <;> have ht := tin v <;> tauto
          refine ⟨R ∪ T, mem.mpr ⟨?_, ?_⟩, ?_⟩
          · intro v hv
            rcases Finset.mem_union.mp hv with hv | hv
            · exact (rout v hv).1
            · exact (Finset.mem_filter.mp (tin v hv).1).1
          · intro v hv y hy
            rcases Finset.mem_union.mp hv with hv | hv <;>
              rcases Finset.mem_union.mp hy with hy | hy
            · exact hri v hv y hy
            · exact (tin y hy).2 v hv
            · exact fun e => (tin v hv).2 y hy e.symm
            · exact hti v hv y hy
          · change (⟨(R ∪ T) \ H, (R ∪ T) ∩ H⟩ :
                Sigma (fun _ : Finset V => Finset V)) = ⟨R, T⟩
            rw [parts.1, parts.2]
        · intro S hS
          rfl
      _ = _ := by rw [Finset.sum_sigma]
  let z (R : Finset V) : ℝ := ∑ T ∈ spineConfigs G (A R), ∏ v ∈ T, w v
  have prodBound (T : Finset V) :
      (∏ v ∈ T, (1 + w v)) ≤ ∏ v ∈ T, Real.exp (w v) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert v T hv ih =>
      rw [Finset.prod_insert hv, Finset.prod_insert hv]
      exact mul_le_mul (by linarith [Real.add_one_le_exp (w v)]) ih
        (Finset.prod_nonneg (fun y _ => by linarith [hw y])) (Real.exp_pos _).le
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0 : ℝ) < 2))
    rw [Real.log_inv] at h
    linarith
  have fiber (R : Finset V) : (z R)^2 ≤ ((spineConfigs G (A R)).card : ℝ) := by
    obtain ⟨J, hJ, hsize⟩ := cap (A R) (fun _ hv => (Finset.mem_filter.mp hv).1)
    obtain ⟨hsub, hInd⟩ := mem.mp hJ
    have hjp : J.powerset ⊆ spineConfigs G (A R) := by
      intro T hT
      have ht := Finset.mem_powerset.mp hT
      exact mem.mpr ⟨ht.trans hsub, fun y hy v hv => hInd y (ht hy) v (ht hv)⟩
    have hcard := Finset.card_le_card hjp
    rw [Finset.card_powerset] at hcard
    have hz : z R ≤ Real.exp (∑ v ∈ A R, w v) := by
      calc
        _ ≤ ∑ T ∈ (A R).powerset, ∏ v ∈ T, w v :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun _ hT => Finset.mem_powerset.mpr (mem.mp hT).1)
            (fun T _ _ => Finset.prod_nonneg (fun v _ => hw v))
        _ = ∏ v ∈ A R, (1 + w v) := by rw [Finset.prod_one_add]
        _ ≤ ∏ v ∈ A R, Real.exp (w v) := prodBound (A R)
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
      _ ≤ _ := by exact_mod_cast hcard
  have moment : (∑ S ∈ spineConfigs G W, score S)^2 ≤
      ((spineConfigs G (W \ H)).card : ℝ) * ((spineConfigs G W).card : ℝ) := by
    have mass := splitWeight (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at mass
    dsimp only [score]
    rw [splitWeight (fun T => ∏ v ∈ T, w v), mass]
    change (∑ R ∈ spineConfigs G (W \ H), z R)^2 ≤ _
    calc
      _ ≤ (∑ _R ∈ spineConfigs G (W \ H), (1 : ℝ)^2) *
            ∑ R ∈ spineConfigs G (W \ H), (z R)^2 := by
        simpa only [one_mul] using
          Finset.sum_mul_sq_le_sq_mul_sq (spineConfigs G (W \ H)) (fun _ => (1 : ℝ)) z
      _ = ((spineConfigs G (W \ H)).card : ℝ) *
            ∑ R ∈ spineConfigs G (W \ H), (z R)^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun R _ => fiber R)) (by positivity)
  let E := (spineConfigs G W).filter (fun S => τ ≤ score S)
  have tail : τ * (E.card : ℝ) ≤ ∑ S ∈ spineConfigs G W, score S := by
    calc
      _ = ∑ _S ∈ E, τ := by simp [mul_comm]
      _ ≤ ∑ S ∈ E, score S := Finset.sum_le_sum fun S hS => (Finset.mem_filter.mp hS).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun S _ _ => Finset.prod_nonneg (fun v _ => hw v))
  exact (pow_le_pow_left₀ (mul_nonneg hτ (Nat.cast_nonneg E.card)) tail 2).trans moment



end Problem

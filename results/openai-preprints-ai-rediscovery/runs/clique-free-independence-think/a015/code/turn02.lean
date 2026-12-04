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

open scoped BigOperators Classical

private theorem trace_choose_upper (t k : ℕ) (ht : 0 < t) :
    (t * k).choose k ≤ (3 * t) ^ k := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hkt : k ≤ t * k := by
    simpa using Nat.mul_le_mul_right k (show 1 ≤ t from ht)
  let x : ℝ := (t : ℝ)⁻¹
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have he : (1 + x) ^ t ≤ (3 : ℝ) := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + x)
      (show 1 + x ≤ Real.exp x by linarith [Real.add_one_le_exp x]) t
    rw [← Real.exp_nat_mul, show (t : ℝ) * x = 1 from mul_inv_cancel₀ ht'.ne'] at h
    exact h.trans (le_of_lt Real.exp_one_lt_three)
  have hc : ((t * k).choose k : ℝ) * x ^ k ≤ (x + 1) ^ (t * k) := by
    rw [add_pow]
    have h := Finset.single_le_sum
      (s := Finset.range (t * k + 1))
      (f := fun j : ℕ => x ^ j * (1 : ℝ) ^ (t * k - j) * ((t * k).choose j : ℝ))
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkt))
    simpa only [one_pow, mul_one, mul_comm] using h
  have hpow : (x + 1) ^ (t * k) ≤ (3 : ℝ) ^ k := by
    rw [add_comm x 1, pow_mul]
    exact pow_le_pow_left₀ (by positivity) he k
  have hdiv : ((t * k).choose k : ℝ) / (t : ℝ) ^ k ≤ (3 : ℝ) ^ k := by
    simpa only [x, div_eq_mul_inv, inv_pow] using hc.trans hpow
  have h := (div_le_iff₀ (pow_pos ht' k)).mp hdiv
  rw [← mul_pow] at h
  exact_mod_cast h

private theorem trace_choose_lower (b k : ℕ) : b ^ k ≤ (b * k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      b ^ (k + 1) = b ^ k * b := pow_succ _ _
      _ ≤ (b * k).choose k * b.choose 1 := by
        simpa using Nat.mul_le_mul_right b ih
      _ ≤ (b * k + b).choose (k + 1) := by
        first
        | exact _root_.Problem.Problem.overlay_choose_product _ _ _ _
        | exact _root_.Problem.overlay_choose_product _ _ _ _
      _ = _ := by rw [Nat.mul_succ]

private theorem trace_incidence_sum {V J : Type*} (U : Finset V) (B : Finset J)
    (p : J → Finset V) (a m : ℕ) (ham : a ≤ m)
    (hb : ∀ j ∈ B, p j ∈ U.powersetCard a) :
    (∑ W ∈ U.powersetCard m, (B.filter (fun j => p j ⊆ W)).card) * U.card.choose a ≤
      (U.powersetCard m).card * (B.card * m.choose a) := by
  classical
  have col (j : J) (hj : j ∈ B) :
      ((U.powersetCard m).filter (fun W => p j ⊆ W)).card ≤
        (U.card - a).choose (m - a) := by
    obtain ⟨hpU, hpa⟩ := Finset.mem_powersetCard.mp (hb j hj)
    let T := (U.powersetCard m).filter (fun W => p j ⊆ W)
    let f := fun W : Finset V => W \ p j
    have hinj : Set.InjOn f (↑T : Set (Finset V)) := by
      intro W hW Z hZ heq
      have h₁ := (Finset.mem_filter.mp (show W ∈ T from hW)).2
      have h₂ := (Finset.mem_filter.mp (show Z ∈ T from hZ)).2
      ext v
      by_cases hv : v ∈ p j
      · exact iff_of_true (h₁ hv) (h₂ hv)
      · have hh : v ∈ f W ↔ v ∈ f Z := by rw [heq]
        simpa [f, hv] using hh
    have hsub : T.image f ⊆ (U \ p j).powersetCard (m - a) := by
      intro S hS
      obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨hW', hpW⟩ := Finset.mem_filter.mp (show W ∈ T from hW)
      obtain ⟨hWU, hWm⟩ := Finset.mem_powersetCard.mp hW'
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, ?_⟩
      · intro v hv
        obtain ⟨hvW, hvp⟩ := Finset.mem_sdiff.mp hv
        exact Finset.mem_sdiff.mpr ⟨hWU hvW, hvp⟩
      · simp only [f, Finset.card_sdiff_of_subset hpW, hWm, hpa]
    calc
      T.card = (T.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((U \ p j).powersetCard (m - a)).card := Finset.card_le_card hsub
      _ = _ := by rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hpU, hpa]
  have htranspose :
      (∑ W ∈ U.powersetCard m, (B.filter (fun j => p j ⊆ W)).card) =
      ∑ j ∈ B, ((U.powersetCard m).filter (fun W => p j ⊆ W)).card := by
    calc
      _ = ∑ W ∈ U.powersetCard m, ∑ j ∈ B, if p j ⊆ W then (1 : ℕ) else 0 := by
        simp
      _ = ∑ j ∈ B, ∑ W ∈ U.powersetCard m, if p j ⊆ W then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ = _ := by simp
  have hbin : U.card.choose m * m.choose a =
      U.card.choose a * (U.card - a).choose (m - a) := by
    first
    | exact Nat.choose_mul _ _ _ ham
    | exact Nat.choose_mul _ ham
    | exact Nat.choose_mul ham
    | exact?
  rw [htranspose]
  calc
    _ ≤ (∑ _j ∈ B, (U.card - a).choose (m - a)) * U.card.choose a :=
      Nat.mul_le_mul_right _ (Finset.sum_le_sum col)
    _ = B.card * (U.card.choose a * (U.card - a).choose (m - a)) := by
      simp [nsmul_eq_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = _ := by rw [← hbin, Finset.card_powersetCard]; ring

theorem square_count_induced_witness {V : Type} [Fintype V] (G : SimpleGraph V)
    (k t : ℕ) (hk : 0 < k) (ht : 2 ≤ t)
    (hsize : (6 * t) ^ 2 * k ≤ Fintype.card V)
    (hfew : (((Finset.univ : Finset V).powersetCard k).filter
      (fun S : Finset V => G.IsIndepSet (S : Set V))).card ^ 2 ≤ (Fintype.card V).choose k) :
    ∃ W : Finset V, W.card = t * k ∧
      (∀ S : Finset V, S ⊆ W → G.IsIndepSet (S : Set V) → S.card < k) ∧
      (G.edgeFinset.filter (fun z => z.toFinset ⊆ W)).card * (Fintype.card V).choose 2 ≤
        2 * G.edgeFinset.card * (t * k).choose 2 := by
  classical
  let n := Fintype.card V
  let m := t * k
  let U : Finset V := Finset.univ
  let T := U.powersetCard m
  let F : Finset (Finset V) :=
    (U.powersetCard k).filter (fun S : Finset V => G.IsIndepSet (S : Set V))
  let i := fun W : Finset V => (F.filter (fun S => S ⊆ W)).card
  let e := fun W : Finset V => (G.edgeFinset.filter (fun z => z.toFinset ⊆ W)).card
  let A := G.edgeFinset.card * m.choose 2
  have hkm : k ≤ m := by
    simpa [m] using Nat.mul_le_mul_right k (show 1 ≤ t by omega)
  have h2m : 2 ≤ m := by
    dsimp [m]
    have h := Nat.mul_le_mul_left t (show 1 ≤ k from hk)
    omega
  have htbase : t ≤ (6 * t) ^ 2 := by
    nlinarith [Nat.mul_le_mul_left t (show 1 ≤ t by omega)]
  have hmn : m ≤ n := (Nat.mul_le_mul_right k htbase).trans hsize
  have hT : 0 < T.card := by
    simpa only [T, U, Finset.card_powersetCard, Finset.card_univ, n] using
      Nat.choose_pos hmn
  have hscale : (2 * m.choose k) ^ 2 ≤ n.choose k := by
    have htwo : 2 ≤ (2 : ℕ) ^ k := by
      cases k with
      | zero => omega
      | succ j =>
        rw [pow_succ]
        have hj : 0 < (2 : ℕ) ^ j := by positivity
        omega
    have hh : 2 * m.choose k ≤ (6 * t) ^ k := calc
      _ ≤ 2 ^ k * (3 * t) ^ k :=
        Nat.mul_le_mul htwo (trace_choose_upper t k (by omega))
      _ = _ := by rw [← mul_pow]; congr 1 <;> ring
    calc
      _ ≤ ((6 * t) ^ k) ^ 2 := pow_le_pow_left' hh 2
      _ = ((6 * t) ^ 2) ^ k := by simp only [← pow_mul, Nat.mul_comm k 2]
      _ ≤ ((6 * t) ^ 2 * k).choose k := trace_choose_lower _ _
      _ ≤ _ := by first | exact Nat.choose_le_choose k hsize | exact?
  have hsmall : F.card * (2 * m.choose k) ≤ n.choose k := by
    rcases le_total F.card (2 * m.choose k) with h | h
    · exact (Nat.mul_le_mul_right _ h).trans (by simpa only [pow_two] using hscale)
    · exact (Nat.mul_le_mul_left _ h).trans (by simpa only [pow_two, F, U, n] using hfew)
  have hI : (∑ W ∈ T, i W) * n.choose k ≤ T.card * (F.card * m.choose k) := by
    simpa only [T, i, U, n, id_eq, Finset.card_univ] using
      trace_incidence_sum U F id k m hkm (fun S hS => (Finset.mem_filter.mp hS).1)
  have hedge (z : Sym2 V) (hz : z ∈ G.edgeFinset) : z.toFinset ∈ U.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    first
    | exact?
    | induction z using Sym2.inductionOn with
      | _ x y =>
        have hxy : G.Adj x y := by simpa using hz
        have hn : x ≠ y := hxy.ne
        calc
          _ = ({x, y} : Finset V).card := by
            apply congrArg Finset.card
            ext v
            first
            | simpa [eq_comm]
            | simpa [Sym2.mem_iff, eq_comm]
            | exact?
          _ = 2 := by simp [hn]
  have hE : (∑ W ∈ T, e W) * n.choose 2 ≤ T.card * A := by
    simpa only [T, e, A, U, n, Finset.card_univ] using
      trace_incidence_sum U G.edgeFinset (fun z => z.toFinset) 2 m h2m hedge
  have hhalf : 2 * (∑ W ∈ T, i W) ≤ T.card := by
    by_contra! hh
    have h₁ := Nat.mul_lt_mul_of_pos_right hh (Nat.choose_pos (hkm.trans hmn))
    have h₂ := Nat.mul_le_mul_left 2 hI
    have h₃ := Nat.mul_le_mul_left T.card hsmall
    nlinarith only [h₁, h₂, h₃]
  have hex : ∃ W ∈ T, i W = 0 ∧ e W * n.choose 2 ≤ 2 * A := by
    by_contra hn
    have hall (W : Finset V) (hw : W ∈ T) :
        2 * A + 1 ≤ (2 * A + 1) * i W + e W * n.choose 2 := by
      by_cases hz : i W = 0
      · have hbad : ¬ e W * n.choose 2 ≤ 2 * A := fun h => hn ⟨W, hw, hz, h⟩
        omega
      · have h := Nat.mul_le_mul_left (2 * A + 1) (show 1 ≤ i W by omega)
        simp only [mul_one] at h
        omega
    have hsum := Finset.sum_le_sum hall
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul] at hsum
    have hmul := Nat.mul_le_mul_right (2 * A + 1) hhalf
    nlinarith only [hsum, hmul, hE, hT]
  obtain ⟨W, hw, hi, he⟩ := hex
  refine ⟨W, (Finset.mem_powersetCard.mp hw).2, ?_, ?_⟩
  · intro S hSW hs
    by_contra! hSk
    obtain ⟨B, hBS, hBk⟩ := Finset.exists_subset_card_eq hSk
    have hb : G.IsIndepSet (B : Set V) := by
      intro x hx y hy hxy
      exact hs (hBS hx) (hBS hy) hxy
    have hBF : B ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBk⟩, hb⟩
    have hpos : 0 < i W := Finset.card_pos.mpr
      ⟨B, Finset.mem_filter.mpr ⟨hBF, fun _ hx => hSW (hBS hx)⟩⟩
    omega
  · simpa only [e, n, A, m, Nat.mul_assoc] using he



end Problem

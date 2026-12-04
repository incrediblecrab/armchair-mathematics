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

open scoped BigOperators Classical in
theorem seed_degree_floor {V : Type} [Fintype V] (G : SimpleGraph V) (q : ℕ)
    (hn : 0 < Fintype.card V)
    (hcut : 4 * (G.indepNum * q) ≤ Fintype.card V) :
    (q : ℝ) ≤ averageDegree G := by
  classical
  let W := Finset.univ.filter (fun v : V => G.degree v < 2 * q)
  let F : Finset (Finset V) :=
    W.powerset.filter (fun A : Finset V => G.IsIndepSet (A : Set V))
  have h0 : (∅ : Finset V) ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    intro x hx
    have hf : False := by simpa using hx
    exact hf.elim
  obtain ⟨I, hIF, hmax⟩ := Finset.exists_max_image F Finset.card ⟨∅, h0⟩
  have hIW : I ⊆ W := Finset.mem_powerset.mp (Finset.mem_filter.mp hIF).1
  have hI : G.IsIndepSet (I : Set V) := (Finset.mem_filter.mp hIF).2
  have hα : I.card ≤ G.indepNum := by
    have hN : G.IsNIndepSet I.card I := ⟨hI, rfl⟩
    first | exact hN.le_indepNum | exact hI.card_le_indepNum | exact?
  let ball (v : V) := insert v (G.neighborFinset v)
  have hdom : W ⊆ I.biUnion ball := by
    intro v hv
    by_cases hmem : v ∈ I
    · exact Finset.mem_biUnion.mpr ⟨v, hmem, Finset.mem_insert_self _ _⟩
    · by_contra hmiss
      have hnon (u : V) (hu : u ∈ I) : ¬ G.Adj u v := by
        intro huv
        exact hmiss (Finset.mem_biUnion.mpr
          ⟨u, hu, Finset.mem_insert.mpr (Or.inr (by simpa using huv))⟩)
      have hind : G.IsIndepSet ((insert v I : Finset V) : Set V) := by
        intro x hx y hy hxy
        change x ∈ insert v I at hx
        change y ∈ insert v I at hy
        rcases Finset.mem_insert.mp hx with hx | hx <;>
          rcases Finset.mem_insert.mp hy with hy | hy
        · exact (hxy (hx.trans hy.symm)).elim
        · subst x
          exact fun h => hnon y hy h.symm
        · subst y
          exact hnon x hx
        · exact hI hx hy hxy
      have hinsW : insert v I ⊆ W := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hv
        · exact hIW hx
      have hins : insert v I ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hinsW, hind⟩
      have hh := hmax (insert v I) hins
      change (insert v I).card ≤ I.card at hh
      rw [Finset.card_insert_of_notMem hmem] at hh
      omega
  have hb (v : V) (hv : v ∈ I) : (ball v).card ≤ 2 * q := by
    have hd : G.degree v < 2 * q := (Finset.mem_filter.mp (hIW hv)).2
    calc
      (ball v).card ≤ (G.neighborFinset v).card + 1 := Finset.card_insert_le _ _
      _ = G.degree v + 1 := by simp
      _ ≤ 2 * q := hd
  have hw : W.card ≤ G.indepNum * (2 * q) := calc
    W.card ≤ (I.biUnion ball).card := Finset.card_le_card hdom
    _ ≤ ∑ v ∈ I, (ball v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ I, 2 * q := Finset.sum_le_sum hb
    _ = I.card * (2 * q) := by simp
    _ ≤ G.indepNum * (2 * q) := Nat.mul_le_mul_right _ hα
  let Z := Finset.univ \ W
  have hz : Z.card * (2 * q) ≤ 2 * G.edgeFinset.card := calc
    _ = ∑ _v ∈ Z, 2 * q := by simp
    _ ≤ ∑ v ∈ Z, G.degree v := by
      apply Finset.sum_le_sum
      intro v hv
      apply Nat.le_of_not_gt
      intro h
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ Z) (by intros; exact Nat.zero_le _)
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hw' : 2 * (G.indepNum * (2 * q)) ≤ Fintype.card V := by
    calc
      _ = 4 * (G.indepNum * q) := by ring
      _ ≤ _ := hcut
  have hzc : Z.card = Fintype.card V - W.card := by
    change (Finset.univ \ W).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ]
  have hnz : Fintype.card V ≤ 2 * Z.card := by omega
  have hnat : q * Fintype.card V ≤ 2 * G.edgeFinset.card := calc
    _ ≤ q * (2 * Z.card) := Nat.mul_le_mul_left q hnz
    _ = Z.card * (2 * q) := by ring
    _ ≤ _ := hz
  change (q : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)
  apply (le_div_iff₀ (show (0 : ℝ) < Fintype.card V by exact_mod_cast hn)).mpr
  exact_mod_cast hnat

open scoped Classical in
theorem logarithmic_seed_budget (hp : P) (r : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (s k q L : ℕ),
        G.CliqueFree r → G.indepNum ≤ k → 0 < s →
        4 * (k * q) ≤ s → s ≤ Fintype.card V → 2 ≤ q →
        averageDegree G ≤ (L : ℝ) / (Fintype.card V : ℝ) →
        c * (s : ℝ)^2 * Real.log (q : ℝ) ≤ (k : ℝ) * (L : ℝ) := by
  obtain ⟨c, hc, hG⟩ := hp r
  refine ⟨c, hc, ?_⟩
  intro V inst G s k q L hcl hi hs hcut hsize hq hL
  have hn : 0 < Fintype.card V := hs.trans_le hsize
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hqd := seed_degree_floor G q hn
    ((Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right q hi)).trans (hcut.trans hsize))
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hd := hqR.trans hqd
  have hdpos : 0 < averageDegree G := by linarith
  have hpG := (div_le_iff₀ hdpos).mp (hG V G hcl hd)
  have hsum := (le_div_iff₀ hnR).mp hL
  have hlog : Real.log (q : ℝ) ≤ Real.log (averageDegree G) :=
    Real.log_le_log (by linarith) hqd
  have hlog0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
  have hsR : (s : ℝ) ≤ Fintype.card V := by exact_mod_cast hsize
  calc
    c * (s : ℝ)^2 * Real.log (q : ℝ)
        ≤ c * (Fintype.card V : ℝ)^2 * Real.log (averageDegree G) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hsR _) hc.le) hlog hlog0
        (mul_nonneg hc.le (sq_nonneg _))
    _ = (c * (Fintype.card V : ℝ) * Real.log (averageDegree G)) *
        (Fintype.card V : ℝ) := by ring
    _ ≤ ((G.indepNum : ℝ) * averageDegree G) * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right hpG hnR.le
    _ = (G.indepNum : ℝ) * (averageDegree G * (Fintype.card V : ℝ)) := mul_assoc _ _ _
    _ ≤ (k : ℝ) * (L : ℝ) :=
      mul_le_mul (by exact_mod_cast hi) hsum (mul_nonneg hdpos.le hnR.le) (Nat.cast_nonneg _)



end Problem

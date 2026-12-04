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
private theorem uniform_pattern_moment {V J : Type} [Fintype V]
    (m : ℕ) (T : Finset J) (foot : J → Finset V)
    (hs : ∀ j ∈ T, (foot j).card ≤ m) :
    (∑ S ∈ (Finset.univ : Finset V).powersetCard m,
      (T.filter (fun j => foot j ⊆ S)).card) =
      ∑ j ∈ T, (Fintype.card V - (foot j).card).choose (m - (foot j).card) := by
  classical
  let Q := (Finset.univ : Finset V).powersetCard m
  have hext (A : Finset V) (ha : A.card ≤ m) :
      (Q.filter (fun S => A ⊆ S)).card =
        (Fintype.card V - A.card).choose (m - A.card) := by
    let B := (Finset.univ : Finset V) \ A
    calc
      _ = (B.powersetCard (m - A.card)).card := by
        apply Finset.card_bij (fun S _ => S \ A)
        · intro S hS
          obtain ⟨hQ, hAS⟩ := Finset.mem_filter.mp hS
          have hsize : S.card = m := (Finset.mem_powersetCard.mp hQ).2
          apply Finset.mem_powersetCard.mpr
          refine ⟨?_, ?_⟩
          · intro x hx
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
          · rw [Finset.card_sdiff_of_subset hAS, hsize]
        · intro S hS R hR he
          have hAS : A ⊆ S := (Finset.mem_filter.mp hS).2
          have hAR : A ⊆ R := (Finset.mem_filter.mp hR).2
          apply Finset.ext
          intro x
          by_cases hx : x ∈ A
          · exact iff_of_true (hAS hx) (hAR hx)
          · have hh : x ∈ S \ A ↔ x ∈ R \ A := by rw [he]
            simpa [hx] using hh
        · intro R hR
          obtain ⟨hRB, hcard⟩ := Finset.mem_powersetCard.mp hR
          have hn (x : V) (hx : x ∈ R) : x ∉ A := (Finset.mem_sdiff.mp (hRB hx)).2
          have hd : Disjoint R A := Finset.disjoint_left.mpr (by
            intro x hx
            exact hn x hx)
          refine ⟨R ∪ A, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
          · apply Finset.mem_powersetCard.mpr
            refine ⟨Finset.subset_univ _, ?_⟩
            rw [Finset.card_union_of_disjoint hd, hcard, Nat.sub_add_cancel ha]
          · exact fun _ hx => Finset.mem_union.mpr (Or.inr hx)
          · apply Finset.ext
            intro x
            by_cases hx : x ∈ A
            · have hnot : x ∉ R := fun hr => hn x hr hx
              simp [hx, hnot]
            · simp [hx]
      _ = _ := by
        rw [Finset.card_powersetCard]
        simp only [B, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
  have indicator {I : Type} (X : Finset I) (p : I → Prop) :
      (X.filter p).card = ∑ i ∈ X, if p i then (1 : ℕ) else 0 := by
    calc
      _ = ∑ _i ∈ X.filter p, (1 : ℕ) := by simp
      _ = _ := by rw [Finset.sum_filter]
  calc
    _ = ∑ S ∈ Q, ∑ j ∈ T, if foot j ⊆ S then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl (fun S _ => indicator T (fun j => foot j ⊆ S))
    _ = ∑ j ∈ T, ∑ S ∈ Q, if foot j ⊆ S then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (indicator Q (fun S => foot j ⊆ S)).symm.trans (hext (foot j) (hs j hj))

open scoped BigOperators Classical in
set_option maxHeartbeats 2000000 in
theorem binomial_altered_induced_graph {V : Type} [Fintype V] (G : SimpleGraph V)
    (r k m b L : ℕ) (F : Finset (Finset V)) (hm : 2 ≤ m)
    (hn : ∀ C ∈ F, C.Nonempty) (hs : ∀ C ∈ F, C.card ≤ m)
    (hcover : ∀ T : Finset V, G.IsNClique r T ∨ G.IsNIndepSet k T →
      ∃ C ∈ F, C ⊆ T)
    (hbudget :
      (L + 1) * (∑ C ∈ F, (Fintype.card V - C.card).choose (m - C.card)) +
        (b + 1) * ((2 * G.edgeFinset.card) * (Fintype.card V - 2).choose (m - 2)) <
      (Fintype.card V).choose m * ((b + 1) * (L + 1))) :
    ∃ U : Finset V, m ≤ U.card + b ∧ U.card ≤ m ∧
      (G.induce (↑U : Set V)).CliqueFree r ∧
      (G.induce (↑U : Set V)).indepNum < k ∧
      averageDegree (G.induce (↑U : Set V)) ≤ (L : ℝ) / (U.card : ℝ) := by
  classical
  let Q := (Finset.univ : Finset V).powersetCard m
  let bad (S : Finset V) := F.filter (fun C => C ⊆ S)
  let arcs (S : Finset V) := (S.product S).filter (fun p => G.Adj p.1 p.2)
  let E : Finset (V × V) := Finset.univ.filter (fun p => G.Adj p.1 p.2)
  let ends (p : V × V) : Finset V := {p.1, p.2}
  have hDE : (Finset.univ : Finset G.Dart).card = E.card := by
    apply Finset.card_bij (fun d _ => (d.fst, d.snd))
    · intro d _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩
    · intro x _ y _ he
      change x.toProd = y.toProd at he
      cases x
      cases y
      cases he
      rfl
    · intro p hp
      let d : G.Dart := ⟨p, (Finset.mem_filter.mp hp).2⟩
      exact ⟨d, Finset.mem_univ _, rfl⟩
  have hE : E.card = 2 * G.edgeFinset.card := calc
    _ = (Finset.univ : Finset G.Dart).card := hDE.symm
    _ = Fintype.card G.Dart := Finset.card_univ
    _ = _ := SimpleGraph.dart_card_eq_twice_card_edges G
  have hends (p : V × V) (hp : p ∈ E) : (ends p).card = 2 := by
    have ha : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := ha.ne
    change (insert p.1 ({p.2} : Finset V)).card = 2
    rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]
  have hsub (p : V × V) (S : Finset V) : ends p ⊆ S ↔ p.1 ∈ S ∧ p.2 ∈ S := by
    constructor
    · intro h
      exact ⟨h (by simp [ends]), h (by simp [ends])⟩
    · intro h x hx
      have hx' : x = p.1 ∨ x = p.2 := by simpa [ends] using hx
      rcases hx' with h₁ | h₂
      · simpa only [h₁] using h.1
      · simpa only [h₂] using h.2
  have harcs (S : Finset V) : arcs S = E.filter (fun p => ends p ⊆ S) := by
    apply Finset.ext
    intro p
    simp only [arcs, E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, hsub]
    tauto
  have hArcSum : (∑ S ∈ Q, (arcs S).card) =
      (2 * G.edgeFinset.card) * (Fintype.card V - 2).choose (m - 2) := calc
    _ = ∑ S ∈ Q, (E.filter (fun p => ends p ⊆ S)).card :=
      Finset.sum_congr rfl (fun S _ => congrArg Finset.card (harcs S))
    _ = ∑ p ∈ E, (Fintype.card V - (ends p).card).choose (m - (ends p).card) :=
      uniform_pattern_moment m E ends (fun p hp => (hends p hp).trans_le hm)
    _ = ∑ _p ∈ E, (Fintype.card V - 2).choose (m - 2) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [hends p hp]
    _ = _ := by simp [hE]
  have hBadSum : (∑ S ∈ Q, (bad S).card) =
      ∑ C ∈ F, (Fintype.card V - C.card).choose (m - C.card) :=
    uniform_pattern_moment m F (fun C => C) hs
  have hQcard : Q.card = (Fintype.card V).choose m := by simp [Q, Finset.card_powersetCard]
  let cost (S : Finset V) := (L + 1) * (bad S).card + (b + 1) * (arcs S).card
  have htotal : (∑ S ∈ Q, cost S) < Q.card * ((b + 1) * (L + 1)) := by
    change (∑ S ∈ Q, ((L + 1) * (bad S).card + (b + 1) * (arcs S).card)) < _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hBadSum, hArcSum, hQcard]
    exact hbudget
  have hcheap : ∃ S ∈ Q, cost S < (b + 1) * (L + 1) := by
    by_contra! hall
    have hle : Q.card * ((b + 1) * (L + 1)) ≤ ∑ S ∈ Q, cost S := by
      simpa using (Finset.sum_le_sum
        (f := fun _ => (b + 1) * (L + 1)) (g := cost) hall)
    exact (not_lt_of_ge hle) htotal
  obtain ⟨S, hSQ, hc⟩ := hcheap
  have hmS : S.card = m := (Finset.mem_powersetCard.mp hSQ).2
  change (L + 1) * (bad S).card + (b + 1) * (arcs S).card <
    (b + 1) * (L + 1) at hc
  have hb : (bad S).card ≤ b := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (L + 1) (show b + 1 ≤ (bad S).card from h)
    rw [Nat.mul_comm (L + 1) (b + 1)] at hh
    omega
  have hL : (arcs S).card ≤ L := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (b + 1) (show L + 1 ≤ (arcs S).card from h)
    omega
  let pick (z : ↥(bad S)) : V := (hn z.val (Finset.mem_filter.mp z.property).1).choose
  have hpick (z : ↥(bad S)) : pick z ∈ z.val :=
    (hn z.val (Finset.mem_filter.mp z.property).1).choose_spec
  let hits := (bad S).attach.image pick
  let U := S \ hits
  have hUS : U ⊆ S := fun _ hx => (Finset.mem_sdiff.mp hx).1
  have hhits : hits.card ≤ b := calc
    hits.card ≤ (bad S).attach.card := Finset.card_image_le
    _ = (bad S).card := by simp
    _ ≤ b := hb
  have hsize : m ≤ U.card + b := by
    have hSU : S ⊆ U ∪ hits := by
      intro x hx
      by_cases h : x ∈ hits
      · exact Finset.mem_union.mpr (Or.inr h)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, h⟩))
    exact hmS.ge.trans ((Finset.card_le_card hSU).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hhits _)))
  have hforbid {T : Finset V} (hTU : T ⊆ U)
      (ht : G.IsNClique r T ∨ G.IsNIndepSet k T) : False := by
    obtain ⟨C, hCF, hCT⟩ := hcover T ht
    let z : ↥(bad S) := ⟨C, Finset.mem_filter.mpr
      ⟨hCF, fun _ hx => hUS (hTU (hCT hx))⟩⟩
    have hh : pick z ∈ hits := Finset.mem_image.mpr ⟨z, by simp, rfl⟩
    exact (Finset.mem_sdiff.mp (hTU (hCT (hpick z)))).2 hh
  let H := G.induce (↑U : Set V)
  let e : ↥U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap (T : Finset ↥U) : T.map e ⊆ U := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
    exact v.property
  have hcl : H.CliqueFree r := by
    intro T ht
    apply hforbid (hmap T)
    refine Or.inl ⟨?_, by simpa only [Finset.card_map] using ht.2⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp hy
    exact ht.1 ha ha' (fun h => hxy (congrArg e h))
  have hi : H.indepNum < k := by
    by_contra! hk
    obtain ⟨T, ht⟩ : ∃ T : Finset ↥U, H.IsNIndepSet H.indepNum T :=
      SimpleGraph.exists_isNIndepSet_indepNum
    obtain ⟨A, hAT, hcard⟩ := Finset.exists_subset_card_eq
      (show k ≤ T.card by simpa only [ht.2] using hk)
    have hA : H.IsNIndepSet k A :=
      ⟨fun _ hx _ hy hne => ht.1 (hAT hx) (hAT hy) hne, hcard⟩
    apply hforbid (hmap A)
    refine Or.inr ⟨?_, by simpa only [Finset.card_map] using hA.2⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp hy
    exact hA.1 ha ha' (fun h => hxy (congrArg e h))
  let j : H.Dart → ↥(arcs S) := fun d =>
    ⟨(e d.fst, e d.snd), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hUS d.fst.property, hUS d.snd.property⟩, d.adj⟩⟩
  have hj : Function.Injective j := by
    intro x y he
    have h₁ : x.fst = y.fst :=
      e.injective (congrArg (fun p : ↥(arcs S) => p.val.1) he)
    have h₂ : x.snd = y.snd :=
      e.injective (congrArg (fun p : ↥(arcs S) => p.val.2) he)
    have hp : x.toProd = y.toProd := Prod.ext h₁ h₂
    cases x
    cases y
    cases hp
    rfl
  have hedge : 2 * H.edgeFinset.card ≤ L := calc
    _ = Fintype.card H.Dart := (SimpleGraph.dart_card_eq_twice_card_edges H).symm
    _ ≤ Fintype.card ↥(arcs S) := Fintype.card_le_of_injective j hj
    _ = (arcs S).card := Fintype.card_coe _
    _ ≤ L := hL
  refine ⟨U, hsize, (Finset.card_le_card hUS).trans hmS.le, hcl, hi, ?_⟩
  change 2 * (H.edgeFinset.card : ℝ) / (Fintype.card ↥U : ℝ) ≤
    (L : ℝ) / (U.card : ℝ)
  rw [Fintype.card_coe]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hedge



end Problem

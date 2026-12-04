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

open scoped BigOperators

/-- When `A` and `B` are the independent `k`-set families of two graph layers,
the filtered family counts the independent `k`-sets surviving their overlay.
In particular, a strict product bound below `choose n k` eliminates all of them. -/
set_option maxHeartbeats 800000 in
theorem permuted_layer_intersection_bound {V : Type} [Fintype V] [DecidableEq V]
    (k : ℕ) (A B : Finset (Finset V))
    (hA : ∀ s ∈ A, s.card = k) (hB : ∀ s ∈ B, s.card = k) :
    ∃ p : Equiv.Perm V, (Fintype.card V).choose k *
      (A.filter (fun s => s.map p.toEmbedding ∈ B)).card ≤ A.card * B.card := by
  classical
  let Ω : Finset (Equiv.Perm V) := Finset.univ
  let K := (Finset.univ : Finset V).powersetCard k
  let send (p : Equiv.Perm V) (s : Finset V) := s.map p.toEmbedding
  let fib (s t : Finset V) := Ω.filter (fun p => send p s = t)
  have move {t u : Finset V} (he : t.card = u.card) :
      ∃ g : Equiv.Perm V, send g t = u := by
    let splitF (z : Finset V) : V ≃ (↥z ⊕ ↥((Finset.univ : Finset V) \ z)) :=
      { toFun := fun x => if hx : x ∈ z then Sum.inl ⟨x, hx⟩
            else Sum.inr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
        invFun := Sum.elim (fun a => a.val) (fun b => b.val)
        left_inv := by
          intro x
          by_cases hx : x ∈ z <;> simp [hx]
        right_inv := by
          intro w
          rcases w with a | b
          · simp [a.property]
          · have hb : b.val ∉ z := (Finset.mem_sdiff.mp b.property).2
            simp [hb] }
    let e : ↥t ≃ ↥u := Fintype.equivOfCardEq (by simpa using he)
    let f : ↥((Finset.univ : Finset V) \ t) ≃ ↥((Finset.univ : Finset V) \ u) :=
      Fintype.equivOfCardEq (by
        simp only [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ t),
          Finset.card_sdiff_of_subset (Finset.subset_univ u), he])
    let g : Equiv.Perm V := (splitF t).trans ((Equiv.sumCongr e f).trans (splitF u).symm)
    refine ⟨g, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      have hspl : splitF t x = Sum.inl (⟨x, hx⟩ : ↥t) := by simp [splitF, hx]
      change (splitF u).symm ((Equiv.sumCongr e f) (splitF t x)) ∈ u
      rw [hspl]
      exact (e ⟨x, hx⟩).property
    · simp [send, he]
  have fiber_le (s t u : Finset V) (he : t.card = u.card) :
      (fib s t).card ≤ (fib s u).card := by
    obtain ⟨g, hg⟩ := move he
    let shift : Equiv.Perm V ↪ Equiv.Perm V :=
      ⟨fun p => p.trans g, by
        intro p q hpq
        apply Equiv.ext
        intro x
        exact g.injective (congrArg (fun z : Equiv.Perm V => z x) hpq)⟩
    have hsub : (fib s t).map shift ⊆ fib s u := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      have hqt : send q s = t := (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change send (q.trans g) s = u
      calc
        _ = send g (send q s) := by simp only [send, Finset.map_map] <;> rfl
        _ = u := by rw [hqt, hg]
    simpa only [Finset.card_map] using Finset.card_le_card hsub
  have indicator {X : Type} (F : Finset X) (p : X → Prop) [DecidablePred p] :
      (F.filter p).card = ∑ x ∈ F, if p x then 1 else 0 := by
    calc
      (F.filter p).card = ∑ _x ∈ F.filter p, (1 : ℕ) := by simp
      _ = _ := by rw [Finset.sum_filter]
  have count (s : Finset V) (C : Finset (Finset V)) :
      (∑ p ∈ Ω, if send p s ∈ C then (1 : ℕ) else 0) =
        ∑ t ∈ C, (fib s t).card := by
    symm
    calc
      _ = ∑ t ∈ C, ∑ p ∈ Ω, if send p s = t then (1 : ℕ) else 0 :=
        Finset.sum_congr rfl (fun t _ => indicator Ω (fun p => send p s = t))
      _ = ∑ p ∈ Ω, ∑ t ∈ C, if send p s = t then (1 : ℕ) else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : send p s ∈ C <;> simp [hp]
  have row (s : Finset V) (hs : s ∈ A) :
      K.card * (∑ p ∈ Ω, if send p s ∈ B then (1 : ℕ) else 0) = Ω.card * B.card := by
    have con (C : Finset (Finset V)) (hC : ∀ t ∈ C, t.card = k) :
        (∑ p ∈ Ω, if send p s ∈ C then (1 : ℕ) else 0) = C.card * (fib s s).card := by
      rw [count s C]
      calc
        _ = ∑ _t ∈ C, (fib s s).card := by
          apply Finset.sum_congr rfl
          intro t ht
          have he := (hC t ht).trans (hA s hs).symm
          exact le_antisymm (fiber_le s t s he) (fiber_le s s t he.symm)
        _ = _ := by simp
    have hmem (p : Equiv.Perm V) : send p s ∈ K := by
      apply Finset.mem_powersetCard.mpr
      exact ⟨Finset.subset_univ _, by simpa [send] using hA s hs⟩
    have hΩ : Ω.card = K.card * (fib s s).card := by
      simpa [hmem] using con K (fun t ht => (Finset.mem_powersetCard.mp ht).2)
    rw [con B hB, hΩ]
    ac_rfl
  let nbad (p : Equiv.Perm V) := (A.filter (fun s => send p s ∈ B)).card
  have total : (∑ p ∈ Ω, K.card * nbad p) = Ω.card * (A.card * B.card) := by
    calc
      _ = K.card * (∑ p ∈ Ω, ∑ s ∈ A, if send p s ∈ B then (1 : ℕ) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        exact congrArg (fun z : ℕ => K.card * z) (indicator A (fun s => send p s ∈ B))
      _ = K.card * (∑ s ∈ A, ∑ p ∈ Ω, if send p s ∈ B then (1 : ℕ) else 0) := by
        rw [Finset.sum_comm]
      _ = ∑ _s ∈ A, Ω.card * B.card := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun s hs => row s hs)
      _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have hk : K.card = (Fintype.card V).choose k := by simp [K]
  by_contra! h
  have hm (p : Equiv.Perm V) : A.card * B.card + 1 ≤ K.card * nbad p := by
    rw [hk]
    exact Nat.succ_le_of_lt (h p)
  have hle : (∑ _p ∈ Ω, A.card * B.card + 1) ≤ ∑ p ∈ Ω, K.card * nbad p :=
    Finset.sum_le_sum (fun p _ => hm p)
  have hc : (∑ _p ∈ Ω, A.card * B.card + 1) = Ω.card * (A.card * B.card + 1) := by simp
  rw [hc, total, Nat.mul_succ] at hle
  have hp : 0 < Ω.card := Finset.card_pos.mpr ⟨Equiv.refl V, Finset.mem_univ _⟩
  omega



end Problem

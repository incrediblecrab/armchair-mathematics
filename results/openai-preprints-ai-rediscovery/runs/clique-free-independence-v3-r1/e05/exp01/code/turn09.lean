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

namespace IncLift

variable {I C V : Type}

def Off (i : I) (u v : I → C) : Prop := ∀ j, j ≠ i → u j = v j

def Along (E : I → Set V) (i : I) (p q : (I → C) × V) : Prop :=
  p.2 ∈ E i ∧ q.2 ∈ E i ∧ Off i p.1 q.1

theorem mismatch {i : I} {u v : I → C} (h : Off i u v) (hne : u ≠ v) :
    u i ≠ v i := by
  intro e
  apply hne
  funext j
  by_cases hj : j = i
  · simpa only [hj] using e
  · exact h j hj

variable (E : I → Set V) (σ : I → ((I → C) × V) → Bool)

def graph : SimpleGraph ((I → C) × V) where
  Adj p q := ∃ i, Along E i p q ∧ σ i p ≠ σ i q
  symm := ⟨by
    rintro p q ⟨i,⟨hp,hq,hoff⟩,hne⟩
    exact ⟨i,⟨hq,hp,fun j hj => (hoff j hj).symm⟩,hne.symm⟩⟩
  loopless := ⟨by rintro p ⟨i,_,h⟩; exact h rfl⟩

variable (lin : ∀ i j x y, x ∈ E i → y ∈ E i → x ∈ E j → y ∈ E j → x ≠ y → i = j)

include lin in
theorem unique_axis {p q : (I → C) × V} {i j : I} (hpq : p ≠ q)
    (hi : Along E i p q) (hj : Along E j p q) : i = j := by
  by_cases h : p.1 = q.1
  · exact lin i j p.2 q.2 hi.1 hi.2.1 hj.1 hj.2.1 (fun e => hpq (Prod.ext h e))
  · by_contra hn
    exact mismatch hi.2.2 h (hj.2.2 i hn)

theorem bool_triangle {a b c : Bool} (h : a ≠ b) (k : a ≠ c) (l : b ≠ c) : False := by
  cases a <;> cases b <;> cases c <;> simp_all

include lin in
theorem triangle_same_layer {p q z : (I → C) × V}
    (hpq : (graph E σ).Adj p q) (hpz : (graph E σ).Adj p z)
    (hqz : (graph E σ).Adj q z) : p.1 = q.1 := by
  obtain ⟨i,hi,bi⟩ := hpq
  obtain ⟨j,hj,bj⟩ := hpz
  obtain ⟨k,hk,bk⟩ := hqz
  by_contra hn
  have hd := mismatch hi.2.2 hn
  have hij_or_hik : i = j ∨ i = k := by
    by_cases hij : i = j
    · exact Or.inl hij
    · refine Or.inr (by
        by_contra hik
        exact hd ((hj.2.2 i hij).trans (hk.2.2 i hik).symm))
  rcases hij_or_hik with e | e
  · subst j
    have hz : Along E i q z :=
      ⟨hi.2.1,hj.2.1,fun a ha => (hi.2.2 a ha).symm.trans (hj.2.2 a ha)⟩
    have ek := unique_axis E lin (fun e => bk (congrArg (σ k) e)) hz hk
    subst k
    exact bool_triangle bi bj bk
  · subst k
    have hz : Along E i p z :=
      ⟨hi.1,hk.2.1,fun a ha => (hi.2.2 a ha).trans (hk.2.2 a ha)⟩
    have ej := unique_axis E lin (fun e => bj (congrArg (σ j) e)) hz hj
    subst j
    exact bool_triangle bi bj bk

include lin in
theorem slice_triangle_free (S : (I → C) → Set V)
    (hs : ∀ u a b c, a ∈ S u → b ∈ S u → c ∈ S u →
      (graph E σ).Adj (u,a) (u,b) → (graph E σ).Adj (u,a) (u,c) →
      ¬ (graph E σ).Adj (u,b) (u,c))
    {p q z : (I → C) × V} (hp : p.2 ∈ S p.1) (hq : q.2 ∈ S q.1) (hz : z.2 ∈ S z.1)
    (hpq : (graph E σ).Adj p q) (hpz : (graph E σ).Adj p z) :
    ¬ (graph E σ).Adj q z := by
  intro hqz
  obtain ⟨u,a⟩ := p
  obtain ⟨v,b⟩ := q
  obtain ⟨w,c⟩ := z
  have huv : u = v := triangle_same_layer E σ lin hpq hpz hqz
  have huw : u = w := triangle_same_layer E σ lin hpz hpq hqz.symm
  subst v
  subst w
  exact hs u a b c hp hq hz hpq hpz hqz

end IncLift



end Problem

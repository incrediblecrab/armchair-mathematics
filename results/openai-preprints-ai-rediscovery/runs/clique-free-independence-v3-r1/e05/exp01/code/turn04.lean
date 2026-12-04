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

namespace IncScreen

structure Host (V : Type) where
  blocks : Finset (Finset V)
  linear : ∀ {B C : Finset V} {x y : V}, B ∈ blocks → C ∈ blocks →
    x ∈ B → y ∈ B → x ∈ C → y ∈ C → x ≠ y → B = C

namespace Host

variable {V : Type} (H : Host V)

def Linked (x y : V) : Prop :=
  x ≠ y ∧ ∃ B ∈ H.blocks, x ∈ B ∧ y ∈ B

def Col (x y z : V) : Prop :=
  ∃ B ∈ H.blocks, x ∈ B ∧ y ∈ B ∧ z ∈ B

def NoQuad : Prop :=
  ∀ a b c d : V,
    H.Linked a b → H.Linked c d →
    H.Linked a c → H.Linked a d → H.Linked b c → H.Linked b d →
    H.Col a b c ∨ H.Col a b d ∨ H.Col c d a ∨ H.Col c d b

theorem col_forces {B : Finset V} {a b c : V}
    (hB : B ∈ H.blocks) (ha : a ∈ B) (hb : b ∈ B) (hne : a ≠ b)
    (ht : H.Col a b c) : c ∈ B := by
  obtain ⟨C, hC, h1, h2, h3⟩ := ht
  have he := H.linear hC hB h1 h2 ha hb hne
  simpa only [he] using h3

theorem no_rectangle (hq : H.NoQuad) {B C : Finset V}
    (hB : B ∈ H.blocks) (hC : C ∈ H.blocks)
    {a b c d : V} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ C) (hd : d ∈ C)
    (ha' : a ∉ C) (hb' : b ∉ C) (hc' : c ∉ B) (hd' : d ∉ B)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hac : H.Linked a c) (had : H.Linked a d) (hbc : H.Linked b c) :
    ¬ H.Linked b d := by
  intro hbd
  rcases hq a b c d ⟨hab, B, hB, ha, hb⟩ ⟨hcd, C, hC, hc, hd⟩
      hac had hbc hbd with h | h | h | h
  · exact hc' (H.col_forces hB ha hb hab h)
  · exact hd' (H.col_forces hB ha hb hab h)
  · exact ha' (H.col_forces hC hc hd hcd h)
  · exact hb' (H.col_forces hC hc hd hcd h)

variable (σ : Finset V → V → Bool)

def signed : SimpleGraph V where
  Adj x y := ∃ B ∈ H.blocks, x ∈ B ∧ y ∈ B ∧ σ B x ≠ σ B y
  symm := ⟨by
    rintro x y ⟨B,hB,hx,hy,hne⟩
    exact ⟨B,hB,hy,hx,Ne.symm hne⟩⟩
  loopless := ⟨by
    rintro x ⟨B,_,_,_,hne⟩
    exact hne rfl⟩

theorem linked_of_adj {x y : V} (h : (H.signed σ).Adj x y) : H.Linked x y := by
  obtain ⟨B,hB,hx,hy,hne⟩ := h
  exact ⟨fun e => hne (congrArg (σ B) e), B,hB,hx,hy⟩

theorem bits_differ {B : Finset V} {x y : V}
    (hB : B ∈ H.blocks) (hx : x ∈ B) (hy : y ∈ B)
    (h : (H.signed σ).Adj x y) : σ B x ≠ σ B y := by
  obtain ⟨C,hC,hx',hy',hne⟩ := h
  have he := H.linear hC hB hx' hy' hx hy (fun e => hne (congrArg (σ C) e))
  simpa only [he] using hne

theorem col_no_triangle {a b c : V} (ht : H.Col a b c)
    (hab : (H.signed σ).Adj a b) (hac : (H.signed σ).Adj a c)
    (hbc : (H.signed σ).Adj b c) : False := by
  obtain ⟨B,hB,ha,hb,hc⟩ := ht
  have h₁ := H.bits_differ σ hB ha hb hab
  have h₂ := H.bits_differ σ hB ha hc hac
  have h₃ := H.bits_differ σ hB hb hc hbc
  cases h₄ : σ B a <;> cases h₅ : σ B b <;> cases h₆ : σ B c <;>
    simp_all

theorem signed_no_four (hq : H.NoQuad) {a b c d : V}
    (hab : (H.signed σ).Adj a b) (hcd : (H.signed σ).Adj c d)
    (hac : (H.signed σ).Adj a c) (had : (H.signed σ).Adj a d)
    (hbc : (H.signed σ).Adj b c) (hbd : (H.signed σ).Adj b d) : False := by
  rcases hq a b c d (H.linked_of_adj σ hab) (H.linked_of_adj σ hcd)
      (H.linked_of_adj σ hac) (H.linked_of_adj σ had)
      (H.linked_of_adj σ hbc) (H.linked_of_adj σ hbd) with ht | ht | ht | ht
  · exact H.col_no_triangle σ ht hab hac hbc
  · exact H.col_no_triangle σ ht hab had hbd
  · exact H.col_no_triangle σ ht hcd hac.symm had.symm
  · exact H.col_no_triangle σ ht hcd hbc.symm hbd.symm

theorem indep_iff_assignment (S : Set V) :
    (H.signed σ).IsIndepSet S ↔
      ∃ τ : Finset V → Bool, ∀ x ∈ S, ∀ B ∈ H.blocks, x ∈ B → τ B = σ B x := by
  classical
  constructor
  · intro hs
    let τ := fun B : Finset V =>
      if h : ∃ x ∈ S, x ∈ B then σ B h.choose else false
    refine ⟨τ, ?_⟩
    intro x hx B hB hxB
    have e : ∃ y ∈ S, y ∈ B := ⟨x,hx,hxB⟩
    simp only [τ, dif_pos e]
    by_contra hn
    have hne : e.choose ≠ x := fun he => hn (congrArg (σ B) he)
    exact hs e.choose_spec.1 hx hne ⟨B,hB,e.choose_spec.2,hxB,hn⟩
  · rintro ⟨τ,hτ⟩ x hx y hy _ ⟨B,hB,hxB,hyB,hn⟩
    exact hn ((hτ x hx B hB hxB).symm.trans (hτ y hy B hB hyB))

end Host
end IncScreen



end Problem

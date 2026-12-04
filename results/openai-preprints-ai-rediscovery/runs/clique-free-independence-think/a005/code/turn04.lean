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

/-- Count a surviving block by adding `j` of its live vertices and marking
one of the additions. Unlike a majority-of-the-trace bound, this works when
`j ≤ k`: an output `W` pays at most `a * W.card` marked incidences. -/
theorem joint_survival_layer_incidence {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A C : Finset V)
    (B : V → Finset V)
    (hsub : ∀ u ∈ C, B u ⊆ A)
    (hind : ∀ u ∈ C, ∀ x ∈ B u, ∀ y ∈ B u, ¬ G.Adj x y)
    (a k t j : ℕ)
    (hcap : ∀ x ∈ A, (C.filter (fun u => x ∈ B u)).card ≤ a) :
    let Ω := A.powerset.filter (fun K => ∀ x ∈ K, ∀ y ∈ K, ¬ G.Adj x y)
    let live := fun u (J : Finset V) => (B u).filter (fun x => ∀ y ∈ J, ¬ G.Adj x y)
    let good := fun u => Ω.filter (fun J =>
      J.card ≤ k ∧ Disjoint J (B u) ∧ t ≤ (live u J).card)
    let layer := Ω.filter (fun W => j ≤ W.card ∧ W.card ≤ k + j)
    j * (t.choose j * ∑ u ∈ C, (good u).card) ≤ a * ∑ W ∈ layer, W.card := by
  intro Ω live good layer
  have memΩ {W : Finset V} :
      W ∈ Ω ↔ W ⊆ A ∧ ∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y := by
    simp only [Ω, Finset.mem_filter, Finset.mem_powerset]
  let target := fun u => layer.filter (fun W => (W ∩ B u).card = j)
  have per (u : V) (hu : u ∈ C) :
      t.choose j * (good u).card ≤ (target u).card := by
    let F := (good u).sigma (fun J => (live u J).powersetCard j)
    have pack {J L : Finset V} (hg : J ∈ good u) (hl : L ∈ (live u J).powersetCard j) :
        J ∪ L ∈ target u ∧ (J ∪ L) \ B u = J ∧ (J ∪ L) ∩ B u = L := by
      obtain ⟨hJ, hk, hd, _⟩ := Finset.mem_filter.mp hg
      obtain ⟨hJA, hJI⟩ := memΩ.mp hJ
      obtain ⟨hL, hc⟩ := Finset.mem_powersetCard.mp hl
      have hb : L ⊆ B u := fun _ hx => (Finset.mem_filter.mp (hL hx)).1
      have hf {x : V} (hx : x ∈ L) : ∀ y ∈ J, ¬ G.Adj x y :=
        (Finset.mem_filter.mp (hL hx)).2
      have hi : (J ∪ L) ∩ B u = L := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hy⟩
          · exact (Finset.disjoint_left.mp hd hx hy).elim
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, hb hx⟩
      have ho : (J ∪ L) \ B u = J := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hy⟩
          · exact hx
          · exact (hy (hb hx)).elim
        · intro hx
          exact ⟨Or.inl hx, Finset.disjoint_left.mp hd hx⟩
      have hm : J ∪ L ∈ Ω := by
        apply memΩ.mpr
        refine ⟨Finset.union_subset hJA (fun _ hx => hsub u hu (hb hx)), ?_⟩
        intro x hx y hy
        rcases Finset.mem_union.mp hx with hx | hx <;>
          rcases Finset.mem_union.mp hy with hy | hy
        · exact hJI x hx y hy
        · exact fun h => hf hy x hx h.symm
        · exact hf hx y hy
        · exact hind u hu x (hb hx) y (hb hy)
      have hlo := Finset.card_le_card
        (show L ⊆ J ∪ L from fun _ hx => Finset.mem_union.mpr (Or.inr hx))
      have hhi := Finset.card_union_le J L
      have hw : J ∪ L ∈ layer := Finset.mem_filter.mpr ⟨hm, by omega, by omega⟩
      exact ⟨Finset.mem_filter.mpr ⟨hw, hi ▸ hc⟩, ho, hi⟩
    calc
      t.choose j * (good u).card = ∑ _J ∈ good u, t.choose j := by simp [Nat.mul_comm]
      _ ≤ ∑ J ∈ good u, ((live u J).powersetCard j).card := by
        apply Finset.sum_le_sum
        intro J hJ
        rw [Finset.card_powersetCard]
        have ht : t ≤ (live u J).card := (Finset.mem_filter.mp hJ).2.2.2
        first | exact Nat.choose_le_choose j ht | exact Nat.choose_le_choose ht j | exact?
      _ = F.card := by simp [F, Finset.card_sigma]
      _ ≤ (target u).card := by
        apply Finset.card_le_card_of_injOn
          (fun p : Sigma (fun _ : Finset V => Finset V) => p.1 ∪ p.2)
        · rintro ⟨J, L⟩ hp
          obtain ⟨hg, hl⟩ := Finset.mem_sigma.mp hp
          exact (pack hg hl).1
        · rintro ⟨J, L⟩ hp ⟨K, M⟩ hq he
          change J ∪ L = K ∪ M at he
          obtain ⟨hg, hl⟩ := Finset.mem_sigma.mp hp
          obtain ⟨hg', hl'⟩ := Finset.mem_sigma.mp hq
          obtain ⟨_, hJ, hL⟩ := pack hg hl
          obtain ⟨_, hK, hM⟩ := pack hg' hl'
          have h₁ : J = K :=
            hJ.symm.trans ((congrArg (fun W : Finset V => W \ B u) he).trans hK)
          have h₂ : L = M :=
            hL.symm.trans ((congrArg (fun W : Finset V => W ∩ B u) he).trans hM)
          cases h₁
          cases h₂
          rfl
  have count (T : Finset V) (p : V → Prop) [DecidablePred p] :
      (T.filter p).card = ∑ x ∈ T, (if p x then 1 else 0 : ℕ) := by
    calc
      _ = ∑ _x ∈ T.filter p, (1 : ℕ) := by simp
      _ = _ := by rw [Finset.sum_filter]
  have cost (W : Finset V) (hW : W ∈ layer) :
      (∑ u ∈ C, if (W ∩ B u).card = j then j else 0) ≤ a * W.card := by
    calc
      _ ≤ ∑ u ∈ C, (W ∩ B u).card := by
        apply Finset.sum_le_sum
        intro u _
        split_ifs with h
        · exact h.ge
        · exact Nat.zero_le _
      _ = ∑ u ∈ C, ∑ x ∈ W, (if x ∈ B u then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro u _
        have e : W ∩ B u = W.filter (fun x => x ∈ B u) := by ext x; simp
        rw [e]
        exact count W _
      _ = ∑ x ∈ W, ∑ u ∈ C, (if x ∈ B u then 1 else 0 : ℕ) := Finset.sum_comm
      _ ≤ ∑ _x ∈ W, a := by
        apply Finset.sum_le_sum
        intro x hx
        rw [← count]
        exact hcap x ((memΩ.mp (Finset.mem_filter.mp hW).1).1 hx)
      _ = a * W.card := by simp [Nat.mul_comm]
  calc
    j * (t.choose j * ∑ u ∈ C, (good u).card) =
        ∑ u ∈ C, j * (t.choose j * (good u).card) := by simp only [Finset.mul_sum]
    _ ≤ ∑ u ∈ C, j * (target u).card :=
      Finset.sum_le_sum (fun u hu => Nat.mul_le_mul_left j (per u hu))
    _ = ∑ u ∈ C, ∑ W ∈ layer, if (W ∩ B u).card = j then j else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      calc
        _ = ∑ _W ∈ target u, j := by simp [Nat.mul_comm]
        _ = _ := by rw [target, Finset.sum_filter]
    _ = ∑ W ∈ layer, ∑ u ∈ C, if (W ∩ B u).card = j then j else 0 := Finset.sum_comm
    _ ≤ ∑ W ∈ layer, a * W.card := Finset.sum_le_sum cost
    _ = _ := by rw [Finset.mul_sum]



end Problem

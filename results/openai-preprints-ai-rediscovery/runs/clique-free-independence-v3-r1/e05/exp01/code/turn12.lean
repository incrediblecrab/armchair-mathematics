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

namespace IncCover

theorem indepNum_exact {L V : Type} [Fintype L] [Fintype V]
    (G : SimpleGraph V) (K : SimpleGraph (L × V))
    (proj : ∀ {p q : L × V}, K.Adj p q → G.Adj p.2 q.2)
    (layer : ∀ u x y, G.Adj x y → K.Adj (u,x) (u,y)) :
    K.indepNum = Fintype.card L * G.indepNum := by
  classical
  apply Nat.le_antisymm
  · obtain ⟨S,hS⟩ := K.exists_isNIndepSet_indepNum
    obtain ⟨hI,hc⟩ := hS
    let T (u : L) := Finset.univ.filter (fun x : V => (u,x) ∈ S)
    have hT (u : L) : (T u).card ≤ G.indepNum := by
      apply SimpleGraph.IsIndepSet.card_le_indepNum
      intro x hx y hy hne hxy
      have hx' : (u,x) ∈ S := (Finset.mem_filter.mp hx).2
      have hy' : (u,y) ∈ S := (Finset.mem_filter.mp hy).2
      exact hI hx' hy' (fun e => hne (congrArg Prod.snd e)) (layer u x y hxy)
    let F (u : L) := ({u} : Finset L).product (T u)
    have hs : S ⊆ Finset.univ.biUnion F := by
      rintro ⟨u,x⟩ hx
      exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,hx⟩⟩⟩
    calc
      K.indepNum = S.card := hc.symm
      _ ≤ _ := Finset.card_le_card hs
      _ ≤ ∑ u : L, (F u).card := Finset.card_biUnion_le
      _ = ∑ u : L, (T u).card := by simp [F]
      _ ≤ ∑ _u : L, G.indepNum := Finset.sum_le_sum (fun u _ => hT u)
      _ = _ := by simp
  · obtain ⟨S,hI,hc⟩ := G.exists_isNIndepSet_indepNum
    let A := (Finset.univ : Finset L).product S
    have hA : K.IsIndepSet (A : Set (L × V)) := by
      intro p hp q hq _ he
      have hg := proj he
      exact hI (Finset.mem_product.mp hp).2 (Finset.mem_product.mp hq).2 hg.ne hg
    simpa [A,hc] using hA.card_le_indepNum

def axisGraph {V C : Type} (G : SimpleGraph V) : SimpleGraph ((Sym2 V → C) × V) where
  Adj p q := G.Adj p.2 q.2 ∧ ∀ j, j ≠ s(p.2,q.2) → p.1 j = q.1 j
  symm := ⟨by
    rintro p q ⟨h,k⟩
    exact ⟨h.symm,fun j hj => (k j (by simpa only [Sym2.eq_swap] using hj)).symm⟩⟩
  loopless := ⟨fun p h => h.1.ne rfl⟩

theorem axis_indepNum {V C : Type} [DecidableEq V] [Fintype V] [Fintype C]
    (G : SimpleGraph V) :
    (axisGraph (C := C) G).indepNum =
      Fintype.card (Sym2 V → C) * G.indepNum := by
  apply indepNum_exact G (axisGraph (C := C) G)
  · exact fun h => h.1
  · exact fun _ _ _ h => ⟨h,fun _ _ => rfl⟩

noncomputable def axisNeighbors {V C : Type} (G : SimpleGraph V)
    (p : (Sym2 V → C) × V) :
    (axisGraph G).neighborSet p ≃ G.neighborSet p.2 × C := by
  classical
  exact {
    toFun := fun q => (⟨q.val.2,q.property.1⟩, q.val.1 s(p.2,q.val.2))
    invFun := fun a => ⟨(Function.update p.1 s(p.2,a.1.val) a.2, a.1.val),
      a.1.property, fun j hj => (Function.update_of_ne hj _ _).symm⟩
    left_inv := by
      intro q
      apply Subtype.ext
      apply Prod.ext
      · funext j
        by_cases he : j = s(p.2,q.val.2)
        · subst j
          exact Function.update_self _ _ _
        · exact (Function.update_of_ne he _ _).trans (q.property.2 j he)
      · rfl
    right_inv := by
      intro a
      apply Prod.ext
      · rfl
      · exact Function.update_self _ _ _
  }

open scoped Classical in
theorem axis_degree {V C : Type} [Fintype V] [Fintype C] (G : SimpleGraph V)
    (p : (Sym2 V → C) × V) :
    (axisGraph G).degree p = G.degree p.2 * Fintype.card C := by
  simpa only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card,
    Fintype.card_prod] using Fintype.card_congr (axisNeighbors G p)

theorem lift_ratio_bound {a n d q ρ : ℝ} (hd : 1 < d) (hq : 1 ≤ q)
    (hn : 0 < n) (ha : 0 ≤ a) (hr : a*d/(n*Real.log d) ≤ ρ) :
    a*(q*d)/(n*Real.log (q*d)) ≤ q*ρ := by
  have hlog := Real.log_pos hd
  have hqd : d ≤ q*d := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) hd.le]
  have hmono := Real.log_le_log (by linarith : 0 < d) hqd
  have hpos : 0 < n * Real.log (q*d) := mul_pos hn (lt_of_lt_of_le hlog hmono)
  have hr' := (div_le_iff₀ (mul_pos hn hlog)).mp hr
  have hρ : 0 ≤ ρ := le_trans (div_nonneg (mul_nonneg ha (by linarith))
    (mul_pos hn hlog).le) hr
  apply (div_le_iff₀ hpos).mpr
  calc
    a * (q*d) = q*(a*d) := by ring
    _ ≤ q*(ρ*(n*Real.log d)) := mul_le_mul_of_nonneg_left hr' (by linarith)
    _ ≤ q*(ρ*(n*Real.log (q*d))) := by gcongr
    _ = _ := by ring

end IncCover



end Problem

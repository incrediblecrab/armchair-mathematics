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

namespace IncAffineCover

abbrev Layer (A F : Type) := A × F × F

variable {V A F : Type} [Field F] (f : A → F)

def key (s : F) (u : Layer A F) : F × F :=
  (u.2.1 - s * f u.1, u.2.2 - s^2 * f u.1)

def atLevel (s : F) (k : F × F) (a : A) : Layer A F :=
  (a, k.1 + s * f a, k.2 + s^2 * f a)

theorem key_at (s : F) (k : F × F) (a : A) :
    key f s (atLevel f s k a) = k := by
  ext <;> simp [key, atLevel]

theorem at_key (s : F) (u : Layer A F) :
    atLevel f s (key f s u) u.1 = u := by
  rcases u with ⟨a,b,c⟩
  simp [atLevel, key]

variable (m : Sym2 V → F) (G : SimpleGraph V)

def liftGraph : SimpleGraph (Layer A F × V) where
  Adj p q := G.Adj p.2 q.2 ∧ key f (m s(p.2,q.2)) p.1 = key f (m s(p.2,q.2)) q.1
  symm := ⟨by
    rintro p q ⟨h,e⟩
    have hs : s(q.2,p.2) = s(p.2,q.2) := Sym2.eq_swap
    exact ⟨h.symm, by simpa only [hs] using e.symm⟩⟩
  loopless := ⟨fun p h => h.1.ne rfl⟩

def neighbors (p : Layer A F × V) :
    (liftGraph f m G).neighborSet p ≃ G.neighborSet p.2 × A where
  toFun q := (⟨q.val.2,q.property.1⟩,q.val.1.1)
  invFun v :=
    ⟨(atLevel f (m s(p.2,v.1.val)) (key f (m s(p.2,v.1.val)) p.1) v.2, v.1.val),
      v.1.property,(key_at f _ _ _).symm⟩
  left_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · change atLevel f _ (key f _ p.1) q.val.1.1 = q.val.1
      rw [q.property.2, at_key]
    · rfl
  right_inv v := by
    apply Prod.ext <;> rfl

open scoped Classical in
theorem degree [Fintype V] [Fintype A] [Fintype F] (p : Layer A F × V) :
    (liftGraph f m G).degree p = G.degree p.2 * Fintype.card A := by
  simpa only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card,
    Fintype.card_prod] using Fintype.card_congr (neighbors f m G p)

theorem indepNum [Fintype V] [Fintype A] [Fintype F] :
    (liftGraph f m G).indepNum = Fintype.card (Layer A F) * G.indepNum := by
  classical
  let K := liftGraph f m G
  apply Nat.le_antisymm
  · obtain ⟨S,hS,hc⟩ := K.exists_isNIndepSet_indepNum
    let T (u : Layer A F) := Finset.univ.filter (fun x : V => (u,x) ∈ S)
    have hT (u : Layer A F) : (T u).card ≤ G.indepNum := by
      apply SimpleGraph.IsIndepSet.card_le_indepNum
      intro x hx y hy hne hxy
      exact hS (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
        (fun e => hne (congrArg Prod.snd e)) ⟨hxy,rfl⟩
    let B (u : Layer A F) := ({u} : Finset (Layer A F)).product (T u)
    have hs : S ⊆ Finset.univ.biUnion B := by
      rintro ⟨u,x⟩ hx
      exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,Finset.mem_product.mpr
        ⟨Finset.mem_singleton_self _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩⟩
    calc
      _ = S.card := hc.symm
      _ ≤ _ := Finset.card_le_card hs
      _ ≤ ∑ u, (B u).card := Finset.card_biUnion_le
      _ = ∑ u, (T u).card := by simp [B]
      _ ≤ ∑ _u : Layer A F, G.indepNum := Finset.sum_le_sum (fun u _ => hT u)
      _ = _ := by simp
  · obtain ⟨S,hS,hc⟩ := G.exists_isNIndepSet_indepNum
    let T := (Finset.univ : Finset (Layer A F)).product S
    have hT : K.IsIndepSet (T : Set (Layer A F × V)) := by
      intro p hp q hq _ he
      exact hS (Finset.mem_product.mp hp).2 (Finset.mem_product.mp hq).2 he.1.ne he.1
    simpa [T,hc] using hT.card_le_indepNum

theorem average [Fintype V] [Fintype A] [Nonempty A] [Fintype F] :
    averageDegree (liftGraph f m G) = Fintype.card A * averageDegree G := by
  classical
  have he : 2 * (liftGraph f m G).edgeFinset.card =
      Fintype.card (Layer A F) * (2 * G.edgeFinset.card * Fintype.card A) := by
    calc
      _ = ∑ p, (liftGraph f m G).degree p :=
        (liftGraph f m G).sum_degrees_eq_twice_card_edges.symm
      _ = ∑ _u : Layer A F, ∑ x : V, G.degree x * Fintype.card A := by
        rw [Fintype.sum_prod_type]
        simp only [degree]
      _ = _ := by simp [← Finset.sum_mul, G.sum_degrees_eq_twice_card_edges]
  have hr : 2 * ((liftGraph f m G).edgeFinset.card : ℝ) =
      (Fintype.card (Layer A F) : ℝ) * (2 * (G.edgeFinset.card : ℝ) * Fintype.card A) := by
    exact_mod_cast he
  have hc : Fintype.card (Layer A F × V) = Fintype.card (Layer A F) * Fintype.card V :=
    Fintype.card_prod _ _
  unfold averageDegree
  rw [hr, hc, Nat.cast_mul]
  have hn : (Fintype.card (Layer A F) : ℝ) ≠ 0 := by positivity
  by_cases hv : (Fintype.card V : ℝ) = 0
  · simp [hv]
  · field_simp
    <;> ring

theorem ratio_bound {a n d q : ℝ} (hd : 1 < d) (hq : 1 ≤ q)
    (hn : 0 < n) (ha : 0 ≤ a) :
    a*(q*d)/(n*Real.log (q*d)) ≤ q*(a*d/(n*Real.log d)) := by
  have hd₀ : 0 < d := by linarith
  have hqd : d ≤ q*d := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) hd₀.le]
  have hmono := Real.log_le_log hd₀ hqd
  have hdlog := Real.log_pos hd
  calc
    _ ≤ a*(q*d)/(n*Real.log d) := by
      apply div_le_div_of_nonneg_left (by positivity) (mul_pos hn hdlog)
      exact mul_le_mul_of_nonneg_left hmono hn.le
    _ = _ := by ring

end IncAffineCover



end Problem

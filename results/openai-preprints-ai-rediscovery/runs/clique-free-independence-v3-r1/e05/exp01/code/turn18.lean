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

namespace IncTwoCover

structure Cover (V L I K : Type) where
  left : I → V
  right : I → V
  key : I → L → K

namespace Cover

variable {V L I K : Type} (T : Cover V L I K)

def Tile (i : I) (k : K) : Set (L × V) :=
  {p | (p.2 = T.left i ∨ p.2 = T.right i) ∧ T.key i p.1 = k}

def Share (p q : L × V) : Prop :=
  ∃ i k, p ∈ T.Tile i k ∧ q ∈ T.Tile i k

def Rigid : Prop :=
  ∀ (i j k : I) (u v w : L), u ≠ v →
    T.key i u = T.key i v → T.key j u = T.key j w → T.key k v = T.key k w →
    i = j ∨ i = k

theorem capture (hr : T.Rigid) {p q z : L × V} {i : I} {k : K}
    (hp : p ∈ T.Tile i k) (hq : q ∈ T.Tile i k) (hne : p.1 ≠ q.1)
    (hx : T.Share p z) (hy : T.Share q z) : z ∈ T.Tile i k := by
  obtain ⟨j,s,hpj,hzj⟩ := hx
  obtain ⟨l,t,hql,hzl⟩ := hy
  rcases hr i j l p.1 q.1 z.1 hne (hp.2.trans hq.2.symm)
      (hpj.2.trans hzj.2.symm) (hql.2.trans hzl.2.symm) with e | e
  · subst j
    exact ⟨hzj.1,(hzj.2.trans hpj.2.symm).trans hp.2⟩
  · subst l
    exact ⟨hzl.1,(hzl.2.trans hql.2.symm).trans hq.2⟩

theorem projected_adj (G : SimpleGraph V) (he : ∀ i, G.Adj (T.left i) (T.right i))
    {p q : L × V} (h : T.Share p q) (hne : p.2 ≠ q.2) : G.Adj p.2 q.2 := by
  obtain ⟨i,k,hp,hq⟩ := h
  rcases hp.1 with h₁ | h₁ <;> rcases hq.1 with h₂ | h₂
  · exact False.elim (hne (h₁.trans h₂.symm))
  · simpa only [h₁,h₂] using he i
  · simpa only [h₁,h₂] using (he i).symm
  · exact False.elim (hne (h₁.trans h₂.symm))

theorem no_quad (hr : T.Rigid) (G : SimpleGraph V)
    (he : ∀ i, G.Adj (T.left i) (T.right i)) (hfree : G.CliqueFree 4)
    (p : Fin 4 → L × V) (hinj : Function.Injective p)
    (hall : ∀ a b, a ≠ b → T.Share (p a) (p b)) :
    ∃ (a b c : Fin 4) (i : I) (k : K), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      p a ∈ T.Tile i k ∧ p b ∈ T.Tile i k ∧ p c ∈ T.Tile i k := by
  classical
  by_cases hs : ∀ a b, (p a).1 = (p b).1
  · exfalso
    let g : Fin 4 ↪ V := ⟨fun a => (p a).2,
      fun {a b} h => hinj (Prod.ext (hs a b) h)⟩
    let S := Finset.univ.map g
    have hc : G.IsNClique 4 S := by
      constructor
      · intro x hx y hy hxy
        obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
        exact T.projected_adj G he (hall a b (fun e => hxy (congrArg g e))) hxy
      · simp [S]
    first | exact hfree S hc | exact hfree hc
  · push_neg at hs
    obtain ⟨a,b,hne⟩ := hs
    have hab : a ≠ b := fun e => hne (congrArg (fun z => (p z).1) e)
    have third : ∀ x y : Fin 4, ∃ z, x ≠ z ∧ y ≠ z := by decide
    obtain ⟨c,hac,hbc⟩ := third a b
    obtain ⟨i,k,hp,hq⟩ := hall a b hab
    exact ⟨a,b,c,i,k,hab,hac,hbc,hp,hq,
      T.capture hr hp hq hne (hall a c hac) (hall b c hbc)⟩

def endpointGraph : SimpleGraph (L × V) where
  Adj p q := T.Share p q ∧ p.2 ≠ q.2
  symm := ⟨by
    rintro p q ⟨⟨i,k,hp,hq⟩,hne⟩
    exact ⟨⟨i,k,hq,hp⟩,hne.symm⟩⟩
  loopless := ⟨fun p h => h.2 rfl⟩

noncomputable def bit (i : I) (p : L × V) : Bool := by
  classical
  exact decide (p.2 = T.left i)

theorem endpoint_signing {p q : L × V} :
    T.endpointGraph.Adj p q ↔
      ∃ i k, p ∈ T.Tile i k ∧ q ∈ T.Tile i k ∧ T.bit i p ≠ T.bit i q := by
  classical
  constructor
  · rintro ⟨⟨i,k,hp,hq⟩,hne⟩
    refine ⟨i,k,hp,hq,?_⟩
    have hiff : ¬ (p.2 = T.left i ↔ q.2 = T.left i) := by
      intro h
      by_cases ep : p.2 = T.left i
      · exact hne (ep.trans (h.mp ep).symm)
      · have eq : q.2 ≠ T.left i := fun e => ep (h.mpr e)
        exact hne ((hp.1.resolve_left ep).trans (hq.1.resolve_left eq).symm)
    simpa [bit] using hiff
  · rintro ⟨i,k,hp,hq,hne⟩
    refine ⟨⟨i,k,hp,hq⟩,fun e => hne ?_⟩
    simp only [bit,e]

end Cover
end IncTwoCover



end Problem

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

noncomputable def coreClosed {V : Type} (G : SimpleGraph V)
    (A I : Finset V) : Finset V := by
  classical
  exact A.filter fun x => x ∈ I ∨ ∃ y ∈ I, G.Adj y x

theorem mem_coreClosed {V : Type} {G : SimpleGraph V} {A I : Finset V} {x : V} :
    x ∈ coreClosed G A I ↔ x ∈ A ∧ (x ∈ I ∨ ∃ y ∈ I, G.Adj y x) := by
  classical
  simp [coreClosed]

noncomputable def faceExtensions {V : Type} (G : SimpleGraph V)
    (U F : Finset V) : Finset V := by
  classical
  exact U.filter fun x => ∀ a ∈ F, G.Adj a x

theorem mem_faceExtensions {V : Type} {G : SimpleGraph V} {U F : Finset V} {x : V} :
    x ∈ faceExtensions G U F ↔ x ∈ U ∧ ∀ a ∈ F, G.Adj a x := by
  classical
  simp [faceExtensions]

theorem faceExtensions_indep {V : Type} (G : SimpleGraph V) {t : ℕ}
    (hfree : G.CliqueFree (t + 2)) {F : Finset V} (hF : G.IsNClique t F)
    (U : Finset V) : G.IsIndepSet (faceExtensions G U F : Set V) := by
  classical
  rw [SimpleGraph.isIndepSet_iff]
  intro x hx y hy hxy ha
  have hx' := (mem_faceExtensions.mp hx).2
  have hy' := (mem_faceExtensions.mp hy).2
  have hxF : x ∉ F := fun h => (hx' x h).ne rfl
  have hyF : y ∉ F := fun h => (hy' y h).ne rfl
  obtain ⟨hcl, hcard⟩ := hF
  apply hfree (insert y (insert x F))
  constructor
  · simp only [Finset.coe_insert]
    apply SimpleGraph.isClique_insert.mpr
    constructor
    · exact SimpleGraph.isClique_insert.mpr ⟨hcl, fun b hb _ => (hx' b hb).symm⟩
    · intro a ha' _
      rcases ha' with heq | hm
      · subst a
        exact ha.symm
      · exact (hy' a hm).symm
  · simp [hxF, hyF, Ne.symm hxy, hcard]

theorem coreClosed_mono {V : Type} {G : SimpleGraph V} {U I J : Finset V}
    (hIJ : I ⊆ J) : coreClosed G U I ⊆ coreClosed G U J := by
  intro x hx
  obtain ⟨hu, hi | ⟨a, ha, hadj⟩⟩ := mem_coreClosed.mp hx
  · exact mem_coreClosed.mpr ⟨hu, Or.inl (hIJ hi)⟩
  · exact mem_coreClosed.mpr ⟨hu, Or.inr ⟨a, hIJ ha, hadj⟩⟩

theorem expanding_face_two_step {V : Type} (G : SimpleGraph V) {U F : Finset V}
    {v : V} {t : ℕ} {L : ℝ}
    (hexp : ∀ J : Finset V, J ⊆ U → J.Nonempty → G.IsIndepSet (J : Set V) →
      L * J.card < (coreClosed G U J).card)
    (hfree : G.CliqueFree (t + 2)) (hF : G.IsNClique t F) (hv : v ∈ F)
    (hne : (faceExtensions G U F).Nonempty) :
    L * (faceExtensions G U F).card <
      (coreClosed G U (coreClosed G U {v})).card := by
  classical
  have hU : faceExtensions G U F ⊆ U := fun _ hx => (mem_faceExtensions.mp hx).1
  have hN : faceExtensions G U F ⊆ coreClosed G U {v} := by
    intro x hx
    exact mem_coreClosed.mpr ⟨hU hx, Or.inr ⟨v, by simp, (mem_faceExtensions.mp hx).2 v hv⟩⟩
  exact (hexp _ hU hne (faceExtensions_indep G hfree hF U)).trans_le
    (by exact_mod_cast Finset.card_le_card (coreClosed_mono (G := G) (U := U) hN))

noncomputable def linkCliques {V : Type} (G : SimpleGraph V) (U : Finset V)
    (v : V) (k : ℕ) : Finset (Finset V) := by
  classical
  exact ((faceExtensions G U {v}).powersetCard k).filter fun (S : Finset V) =>
    G.IsClique (S : Set V)

theorem mem_linkCliques {V : Type} {G : SimpleGraph V} {U S : Finset V} {v : V} {k : ℕ} :
    S ∈ linkCliques G U v k ↔ S ⊆ faceExtensions G U {v} ∧ S.card = k ∧
      G.IsClique (S : Set V) := by
  classical
  simp only [linkCliques, Finset.mem_filter, Finset.mem_powersetCard]
  tauto

theorem rooted_face_clique {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {U S : Finset V} {v : V} {k : ℕ} (hS : S ∈ linkCliques G U v k) :
    G.IsNClique (k + 1) (insert v S) := by
  classical
  obtain ⟨hN, hcard, hcl⟩ := mem_linkCliques.mp hS
  have ha (x : V) (hx : x ∈ S) : G.Adj v x :=
    (mem_faceExtensions.mp (hN hx)).2 _ (Finset.mem_singleton_self _)
  have hv : v ∉ S := fun h => (ha v h).ne rfl
  constructor
  · rw [Finset.coe_insert]
    exact SimpleGraph.isClique_insert.mpr ⟨hcl, fun x hx _ => ha x hx⟩
  · simp [hv, hcard]

#check Finset.card_bij'
#check Finset.card_sigma
#check Finset.mem_sigma
#check Finset.card_erase_of_mem
#check Finset.erase_insert
#check Finset.insert_erase
#check SimpleGraph.IsClique.mono
#check Finset.sum_const_nat



end Problem

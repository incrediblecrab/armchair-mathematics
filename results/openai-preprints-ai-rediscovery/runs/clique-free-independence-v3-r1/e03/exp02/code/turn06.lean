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

noncomputable def faceExtensions {V : Type} (G : SimpleGraph V)
    (U F : Finset V) : Finset V := by
  classical
  exact U.filter fun x => ∀ a ∈ F, G.Adj a x

theorem mem_faceExtensions {V : Type} {G : SimpleGraph V} {U F : Finset V} {x : V} :
    x ∈ faceExtensions G U F ↔ x ∈ U ∧ ∀ a ∈ F, G.Adj a x := by
  classical
  simp [faceExtensions]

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

theorem linkCliques_card_le {V : Type} (G : SimpleGraph V) (U : Finset V)
    (v : V) (k : ℕ) :
    (linkCliques G U v k).card ≤ (faceExtensions G U {v}).card.choose k := by
  classical
  unfold linkCliques
  exact (Finset.card_filter_le ..).trans_eq (Finset.card_powersetCard ..)

theorem link_extension_count {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (v : V) (k : ℕ) :
    (linkCliques G U v (k+1)).card * (k+1) =
      ∑ S ∈ linkCliques G U v k, (faceExtensions G U (insert v S)).card := by
  classical
  have erase_mem (S : Finset V) (hS : S ∈ linkCliques G U v (k+1))
      (x : V) (hx : x ∈ S) :
      S.erase x ∈ linkCliques G U v k ∧ x ∈ faceExtensions G U (insert v (S.erase x)) := by
    obtain ⟨hN, hc, hcl⟩ := mem_linkCliques.mp hS
    have hs := Finset.erase_subset x S
    constructor
    · refine mem_linkCliques.mpr ⟨hs.trans hN, ?_, ?_⟩
      · simp [Finset.card_erase_of_mem hx, hc]
      · exact fun _ ha _ hb hab => hcl (hs ha) (hs hb) hab
    · obtain ⟨hu, hv⟩ := mem_faceExtensions.mp (hN hx)
      refine mem_faceExtensions.mpr ⟨hu, ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hv _ (Finset.mem_singleton_self _)
      · exact hcl (hs ha) hx (Finset.mem_erase.mp ha).1
  have insert_mem (S : Finset V) (hS : S ∈ linkCliques G U v k)
      (x : V) (hx : x ∈ faceExtensions G U (insert v S)) :
      insert x S ∈ linkCliques G U v (k+1) ∧ x ∉ S := by
    obtain ⟨hN, hc, hcl⟩ := mem_linkCliques.mp hS
    obtain ⟨hu, ha⟩ := mem_faceExtensions.mp hx
    have hxS : x ∉ S := fun h => (ha x (Finset.mem_insert_of_mem h)).ne rfl
    refine ⟨mem_linkCliques.mpr ⟨?_, ?_, ?_⟩, hxS⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact mem_faceExtensions.mpr ⟨hu, fun a hav =>
          ha a (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hav)))⟩
      · exact hN hb
    · simp [hxS, hc]
    · rw [Finset.coe_insert]
      exact SimpleGraph.isClique_insert.mpr
        ⟨hcl, fun b hb _ => (ha b (Finset.mem_insert_of_mem hb)).symm⟩
  let A : Finset (Σ _ : Finset V, V) := (linkCliques G U v (k+1)).sigma fun S => S
  let B : Finset (Σ _ : Finset V, V) :=
    (linkCliques G U v k).sigma fun S => faceExtensions G U (insert v S)
  have hAB : A.card = B.card := by
    refine Finset.card_bij' (s := A) (t := B)
      (fun a _ => ⟨a.1.erase a.2, a.2⟩) (fun b _ => ⟨insert b.2 b.1, b.2⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨S, x⟩ ha
      obtain ⟨hs, hx⟩ := Finset.mem_sigma.mp ha
      change (⟨S.erase x, x⟩ : Σ _ : Finset V, V) ∈
        (linkCliques G U v k).sigma (fun T => faceExtensions G U (insert v T))
      rw [Finset.mem_sigma]
      exact erase_mem S hs x hx
    · rintro ⟨S, x⟩ hb
      obtain ⟨hs, hx⟩ := Finset.mem_sigma.mp hb
      change (⟨insert x S, x⟩ : Σ _ : Finset V, V) ∈
        (linkCliques G U v (k+1)).sigma (fun T => T)
      rw [Finset.mem_sigma]
      exact ⟨(insert_mem S hs x hx).1, Finset.mem_insert_self x S⟩
    · rintro ⟨S, x⟩ ha
      change (⟨insert x (S.erase x), x⟩ : Σ _ : Finset V, V) = ⟨S,x⟩
      rw [Finset.insert_erase (Finset.mem_sigma.mp ha).2]
    · rintro ⟨S, x⟩ hb
      change (⟨(insert x S).erase x, x⟩ : Σ _ : Finset V, V) = ⟨S,x⟩
      obtain ⟨hs, hx⟩ := Finset.mem_sigma.mp hb
      rw [Finset.erase_insert (insert_mem S hs x hx).2]
  have hsum : ∑ S ∈ linkCliques G U v (k+1), S.card =
      (linkCliques G U v (k+1)).card * (k+1) :=
    Finset.sum_const_nat fun S hS => (mem_linkCliques.mp hS).2.1
  simpa only [A, B, Finset.card_sigma, hsum] using hAB

theorem exists_large_rooted_face {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (v : V) (k b : ℕ)
    (h : (faceExtensions G U {v}).card.choose k * b <
      (linkCliques G U v (k+1)).card * (k+1)) :
    ∃ S ∈ linkCliques G U v k, b < (faceExtensions G U (insert v S)).card := by
  classical
  by_contra! hsmall
  rw [link_extension_count] at h
  have hsum := Finset.sum_le_card_nsmul (linkCliques G U v k)
    (fun S => (faceExtensions G U (insert v S)).card) b hsmall
  rw [nsmul_eq_mul] at hsum
  exact (not_lt_of_ge (hsum.trans
    (Nat.mul_le_mul_right b (linkCliques_card_le G U v k)))) h



end Problem

import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


-- from e01/library/l00
theorem independent_certificates_le_sensitivityAt
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (J : Finset (Finset I)) (cert : Finset I → Finset I)
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hc : ∀ B ∈ J, ∀ y : I → Bool,
      (∀ i ∈ cert B, y i = flip x B i) → f y ≠ f x)
    (hind : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint (cert A) B) :
    ∃ y : I → Bool, f y = f x ∧ J.card ≤ sensitivityAt f y := by
  classical
  let U := J.biUnion id
  let Z := U.powerset.filter fun S => f (flip x S) = f x
  have hflip0 : flip x ∅ = x := by
    funext i
    simp [flip]
  have hZ : (∅ : Finset I) ∈ Z :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by rw [hflip0]⟩
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨∅, hZ⟩
  have hs : S ⊆ U ∧ f (flip x S) = f x := by simpa [Z] using hSZ
  have hmiss (B : {B // B ∈ J}) : ∃ i, i ∈ B.val ∧ i ∉ S := by
    by_contra! h
    apply hc B.val B.property (flip x S) ?_ hs.2
    intro i hi
    by_cases hib : i ∈ B.val
    · simp [flip, hib, h i hib]
    · have his : i ∉ S := by
        intro his
        have hiU : i ∈ J.biUnion id := hs.1 his
        obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hiU
        have hne : B.val ≠ A := by
          intro he
          exact hib (he.symm ▸ hiA)
        exact Finset.disjoint_left.mp (hind B.val B.property A hA hne) hi hiA
      simp [flip, hib, his]
  choose g hg hn using hmiss
  have hsing (i : I) (hiU : i ∈ U) (his : i ∉ S) :
      f (flip (flip x S) {i}) ≠ f (flip x S) := by
    have hiZ : insert i S ∉ Z := by
      intro hm
      have hle := hmax (insert i S) hm
      simp [his] at hle
    have hne : f (flip x (insert i S)) ≠ f x := by
      intro he
      exact hiZ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hs.1), he⟩)
    have hflip : flip (flip x S) {i} = flip x (insert i S) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip, his]
      · simp [flip, hk]
    rwa [hflip, hs.2]
  let D : Finset I :=
    Finset.univ.filter fun i => f (flip (flip x S) {i}) ≠ f (flip x S)
  let F : ↥J → ↥D :=
    fun B => ⟨g B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsing _ (Finset.mem_biUnion.mpr ⟨B.val, B.property, hg B⟩) (hn B)⟩⟩
  have hF : Function.Injective F := by
    intro A B hab
    have he : g A = g B := congrArg Subtype.val hab
    by_contra hAB
    have hne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
    exact Finset.disjoint_left.mp (hd A.val A.property B.val B.property hne)
      (hg A) (he.symm ▸ hg B)
  refine ⟨flip x S, hs.2, ?_⟩
  change J.card ≤ D.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

-- from e08/library/l00
namespace MixedCharge

theorem mixed_dimension (h m D G : ℤ)
    (hh : 0 ≤ h) (hh2 : h ≤ 2)
    (hp : 2*m ≤ D+6*h) (hg : h*m ≤ G+3*h)
    (hc : m*(2*D+G) ≤ 3*m^2 + 8*D + 3*G) : m+2*h ≤ 18 := by
  by_contra! hbig
  have hm : 15 ≤ m := by omega
  have h₁ := mul_nonneg (show 0 ≤ 2*m-8 by omega) (show 0 ≤ D+6*h-2*m by omega)
  have h₂ := mul_nonneg (show 0 ≤ m-3 by omega) (show 0 ≤ G+3*h-h*m by omega)
  interval_cases h
  · nlinarith only [hc, h₁, h₂, mul_pos (show 0 < m by omega) (show 0 < m-16 by omega)]
  · nlinarith only [hc, h₁, h₂, mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m-17 by omega)]
  · nlinarith only [hc, h₁, h₂, sq_nonneg (m-15), hm]

end MixedCharge

-- from e09/library/l00
namespace SpectralPacking

noncomputable def step {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (v : (I → Bool) → ℝ) (x : I → Bool) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => f (flip x {i}) ≠ f x), v (flip x {i})

theorem step_domination {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    {v w : (I → Bool) → ℝ} {a : ℝ} (h : ∀ y, v y ≤ a * w y) (x : I → Bool) :
    step f v x ≤ a * step f w x := by
  classical
  unfold step
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h _

theorem step_one {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    step f (fun _ => 1) x = (sensitivityAt f x : ℝ) := by
  classical
  simp [step, sensitivityAt]

end SpectralPacking

namespace SyndromePacking

abbrev Cube (d : ℕ) := Fin d → Bool

def tr {d : ℕ} (x t : Cube d) : Cube d := fun i => Bool.xor (x i) (t i)

theorem tr_cancel {d : ℕ} (x t : Cube d) : tr (tr x t) t = x := by
  funext i
  change Bool.xor (Bool.xor (x i) (t i)) (t i) = x i
  cases x i <;> cases t i <;> rfl

theorem sum_tr {d : ℕ} (t : Cube d) (F : Cube d → ℤ) :
    (∑ x, F (tr x t)) = ∑ x, F x := by
  let e : Cube d ≃ Cube d :=
    ⟨fun x => tr x t, fun x => tr x t, fun x => tr_cancel x t, fun x => tr_cancel x t⟩
  exact e.sum_comp F

def signBit (a b : Bool) : ℤ := if a && b then -1 else 1

def chi {d : ℕ} (a x : Cube d) : ℤ := ∏ i, signBit (a i) (x i)

theorem chi_comm {d : ℕ} (a x : Cube d) : chi a x = chi x a := by
  unfold chi
  apply Finset.prod_congr rfl
  intro i _
  cases a i <;> cases x i <;> rfl

theorem chi_tr {d : ℕ} (a x y : Cube d) :
    chi a (tr x y) = chi a x * chi a y := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change signBit (a i) (Bool.xor (x i) (y i)) =
    signBit (a i) (x i) * signBit (a i) (y i)
  cases a i <;> cases x i <;> cases y i <;> decide

theorem chi_self_mul {d : ℕ} (a x : Cube d) : chi a x * chi a x = 1 := by
  rw [← chi_tr]
  have h : tr x x = fun _ => false := by
    funext i
    change Bool.xor (x i) (x i) = false
    cases x i <;> rfl
  simp [h, chi, signBit]

def unitVec {d : ℕ} (j : Fin d) : Cube d := fun i => decide (i = j)

theorem chi_unit {d : ℕ} (z : Cube d) (j : Fin d) (hj : z j = true) :
    chi z (unitVec j) = -1 := by
  calc
    chi z (unitVec j) = ∏ i : Fin d, (if i = j then (-1 : ℤ) else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i = j
      · subst i
        simp [unitVec, signBit, hj]
      · simp [unitVec, signBit, h]
    _ = -1 := by simp

theorem sum_chi_zero {d : ℕ} (z : Cube d) (j : Fin d) (hj : z j = true) :
    (∑ a, chi z a) = 0 := by
  have h := sum_tr (unitVec j) (chi z)
  simp_rw [chi_tr, chi_unit z j hj, mul_neg_one] at h
  rw [Finset.sum_neg_distrib] at h
  omega

theorem chi_orthogonal {d : ℕ} (x y : Cube d) :
    (∑ a, chi a x * chi a y) = if x = y then (Fintype.card (Cube d) : ℤ) else 0 := by
  classical
  by_cases h : x = y
  · subst y
    simp [chi_self_mul]
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
      by_contra! hh
      exact h (funext hh)
    have hbit : tr x y j = true := by
      change Bool.xor (x j) (y j) = true
      cases hx : x j <;> cases hy : y j <;> simp_all
    simp_rw [← chi_tr]
    simpa only [chi_comm (tr x y)] using sum_chi_zero (tr x y) j hbit

end SyndromePacking



end Problem

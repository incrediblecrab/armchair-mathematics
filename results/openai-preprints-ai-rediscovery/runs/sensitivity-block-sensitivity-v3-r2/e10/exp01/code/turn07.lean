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

theorem sum_tr_nat {d : ℕ} (t : Cube d) (F : Cube d → ℕ) :
    (∑ x, F (tr x t)) = ∑ x, F x := by
  let e : Cube d ≃ Cube d :=
    ⟨fun x => tr x t, fun x => tr x t, fun x => tr_cancel x t, fun x => tr_cancel x t⟩
  exact e.sum_comp F

def rising {d : ℕ} (g : Cube d → Bool) (t : Cube d) : Finset (Cube d) :=
  Finset.univ.filter fun z => g z = false ∧ g (tr z t) = true

theorem sum_indicators {I : Type} (T : Finset I) (p : I → Prop) [DecidablePred p] :
    (∑ i ∈ T, if p i then (1 : ℕ) else 0) = (T.filter p).card := by
  rw [← Finset.sum_filter]
  simp

theorem twice_rising {d : ℕ} (g : Cube d → Bool) (t : Cube d) :
    2 * (rising g t).card = ∑ z, if g (tr z t) ≠ g z then 1 else 0 := by
  classical
  let F : Cube d → ℕ := fun z => if g z = false ∧ g (tr z t) = true then 1 else 0
  have hc : (rising g t).card = ∑ z, F z :=
    (sum_indicators Finset.univ (fun z => g z = false ∧ g (tr z t) = true)).symm
  calc
    _ = (∑ z, F z) + ∑ z, F z := by rw [two_mul, hc]
    _ = (∑ z, F z) + ∑ z, F (tr z t) :=
      congrArg (fun n => (∑ z, F z) + n) (sum_tr_nat t F).symm
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [F]
      rw [tr_cancel]
      cases g z <;> cases g (tr z t) <;> decide

theorem rising_nonempty {d : ℕ} (g : Cube d → Bool) (t : Cube d)
    (ht : ∃ z, g (tr z t) ≠ g z) : (rising g t).Nonempty := by
  obtain ⟨z, hz⟩ := ht
  cases h : g z with
  | false =>
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, ?_⟩⟩
    cases h' : g (tr z t) <;> simp_all
  | true =>
    refine ⟨tr z t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by rwa [tr_cancel]⟩⟩
    cases h' : g (tr z t) <;> simp_all

theorem total_rising_budget {d s : ℕ} {I : Type} (T : Finset I)
    (v : I → Cube d) (g : Cube d → Bool)
    (hs : ∀ z, (T.filter fun i => g (tr z (v i)) ≠ g z).card ≤ s) :
    (∑ i ∈ T, 2 * (rising g (v i)).card) ≤ 2^d*s := by
  classical
  simp_rw [twice_rising]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _z : Cube d, s := by
      apply Finset.sum_le_sum
      intro z _
      rw [sum_indicators]
      exact hs z
    _ = _ := by simp [Cube, Fintype.card_pi]

theorem some_rare_rising {d s : ℕ} {I : Type} (T : Finset I) (hn : T.Nonempty)
    (v : I → Cube d) (g : Cube d → Bool)
    (hs : ∀ z, (T.filter fun i => g (tr z (v i)) ≠ g z).card ≤ s) :
    ∃ i ∈ T, T.card * (2 * (rising g (v i)).card) ≤ 2^d*s := by
  classical
  obtain ⟨i, hi, hmin⟩ := T.exists_min_image (fun j => 2 * (rising g (v j)).card) hn
  refine ⟨i, hi, ?_⟩
  calc
    _ = ∑ _j ∈ T, 2 * (rising g (v i)).card := by simp
    _ ≤ ∑ j ∈ T, 2 * (rising g (v j)).card :=
      Finset.sum_le_sum fun j hj => hmin j hj
    _ ≤ _ := total_rising_budget T v g hs

theorem rare_cell_at_rank_nine {d : ℕ} {I : Type} (T : Finset I)
    (v : I → Cube d) (g : Cube d → Bool) (hd : d ≤ 9) (hn : 30 ≤ T.card)
    (hact : ∀ i ∈ T, ∃ z, g (tr z (v i)) ≠ g z)
    (hs : ∀ z, (T.filter fun i => g (tr z (v i)) ≠ g z).card ≤ 4) :
    ∃ i ∈ T, (rising g (v i)).Nonempty ∧ (rising g (v i)).card ≤ 34 := by
  have hp : 2^d ≤ 512 := by
    calc
      (2 : ℕ)^d ≤ 2^9 := Nat.pow_le_pow_right (by decide) hd
      _ = 512 := by decide
  obtain ⟨i, hi, h⟩ := some_rare_rising T (Finset.card_pos.mp (by omega)) v g hs
  have h' := Nat.mul_le_mul_right (2 * (rising g (v i)).card) hn
  exact ⟨i, hi, rising_nonempty _ _ (hact i hi), by omega⟩

end SyndromePacking



end Problem

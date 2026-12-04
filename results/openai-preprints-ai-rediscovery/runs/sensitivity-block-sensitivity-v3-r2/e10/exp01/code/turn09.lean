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
def tr {d : ℕ} (x t : Cube d) : Cube d := fun j => Bool.xor (x j) (t j)

theorem swap_tr {d : ℕ} (z v t : Cube d) : tr (tr z v) t = tr (tr z t) v := by
  funext j
  change Bool.xor (Bool.xor (z j) (v j)) (t j) =
    Bool.xor (Bool.xor (z j) (t j)) (v j)
  cases z j <;> cases v j <;> cases t j <;> rfl

theorem tr_cancel {d : ℕ} (x t : Cube d) : tr (tr x t) t = x := by
  funext i
  change Bool.xor (Bool.xor (x i) (t i)) (t i) = x i
  cases x i <;> cases t i <;> rfl

def rising {d : ℕ} (g : Cube d → Bool) (t : Cube d) : Finset (Cube d) :=
  Finset.univ.filter fun z => g z = false ∧ g (tr z t) = true

def exits {d : ℕ} (A : Finset (Cube d)) (w : Cube d) : Finset (Cube d) :=
  A.filter fun z => tr z w ∉ A

theorem card_filter_sum {V : Type} (A : Finset V) (p : V → Prop) [DecidablePred p] :
    (A.filter p).card = ∑ z ∈ A, if p z then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter]
  simp

theorem rising_exit_budget {d s : ℕ} {I : Type} [DecidableEq I]
    (T : Finset I) (v : I → Cube d) (g : Cube d → Bool) (j : I) (hj : j ∈ T)
    (hs : ∀ z, (T.filter fun i => g (tr z (v i)) ≠ g z).card ≤ s+1) :
    (∑ i ∈ T.erase j, (exits (rising g (v j)) (v i)).card) ≤
      (rising g (v j)).card * (2*s) := by
  classical
  let A := rising g (v j)
  let U := T.erase j
  let D := fun z : Cube d => U.filter fun i => g (tr z (v i)) ≠ g z
  have hd (z : Cube d) (hz : g (tr z (v j)) ≠ g z) : (D z).card ≤ s := by
    have hm : j ∈ T.filter (fun i => g (tr z (v i)) ≠ g z) :=
      Finset.mem_filter.mpr ⟨hj, hz⟩
    have he : D z = (T.filter (fun i => g (tr z (v i)) ≠ g z)).erase j := by
      ext i
      simp only [D, U, Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [he, Finset.card_erase_of_mem hm]
    have := hs z
    omega
  have hbound (z : Cube d) (hz : z ∈ A) :
      (U.filter fun i => tr z (v i) ∉ A).card ≤ 2*s := by
    obtain ⟨_, hz₀, hz₁⟩ := Finset.mem_filter.mp (show z ∈ rising g (v j) from hz)
    have h₀ := hd z (by simp [hz₀, hz₁])
    have h₁ := hd (tr z (v j)) (by simp [tr_cancel, hz₀, hz₁])
    have hsub : (U.filter fun i => tr z (v i) ∉ A) ⊆ D z ∪ D (tr z (v j)) := by
      intro i hi
      obtain ⟨hiU, hiA⟩ := Finset.mem_filter.mp hi
      by_contra hm
      have h₀' : g (tr z (v i)) = g z := by
        by_contra he
        exact hm (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiU, he⟩))
      have h₁' : g (tr (tr z (v j)) (v i)) = g (tr z (v j)) := by
        by_contra he
        exact hm (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiU, he⟩))
      apply hiA
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀'.trans hz₀,
        (congrArg g (swap_tr z (v i) (v j))).trans (h₁'.trans hz₁)⟩
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  change (∑ i ∈ U, (A.filter fun z => tr z (v i) ∉ A).card) ≤ A.card * (2*s)
  simp_rw [card_filter_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _z ∈ A, 2*s := by
      apply Finset.sum_le_sum
      intro z hz
      rw [← card_filter_sum]
      exact hbound z hz
    _ = _ := by simp

theorem nonperiod_budget {d s b : ℕ} {I : Type} [DecidableEq I]
    (T : Finset I) (v : I → Cube d) (g : Cube d → Bool) (j : I) (hj : j ∈ T)
    (hs : ∀ z, (T.filter fun i => g (tr z (v i)) ≠ g z).card ≤ s+1)
    (hgap : ∀ i ∈ T.erase j, (exits (rising g (v j)) (v i)).Nonempty →
      b ≤ (exits (rising g (v j)) (v i)).card) :
    ((T.erase j).filter fun i => (exits (rising g (v j)) (v i)).Nonempty).card * b ≤
      (rising g (v j)).card * (2*s) := by
  classical
  let U := T.erase j
  let E := fun i => exits (rising g (v j)) (v i)
  let B := U.filter fun i => (E i).Nonempty
  calc
    _ = ∑ _i ∈ B, b := by simp [B, E, U]
    _ ≤ ∑ i ∈ B, (E i).card := Finset.sum_le_sum fun i hi =>
      hgap i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i ∈ U, (E i).card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)
    _ ≤ _ := rising_exit_budget T v g j hj hs

end SyndromePacking



end Problem

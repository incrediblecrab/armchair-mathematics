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

theorem tr_assoc {d : ℕ} (x a b : Cube d) : tr x (tr a b) = tr (tr x a) b := by
  funext j
  change Bool.xor (x j) (Bool.xor (a j) (b j)) = Bool.xor (Bool.xor (x j) (a j)) (b j)
  cases x j <;> cases a j <;> cases b j <;> rfl

def rising {d : ℕ} (g : Cube d → Bool) (t : Cube d) : Finset (Cube d) :=
  Finset.univ.filter fun z => g z = false ∧ g (tr z t) = true

def exits {d : ℕ} (A : Finset (Cube d)) (w : Cube d) : Finset (Cube d) :=
  A.filter fun z => tr z w ∉ A

def tripleCell {d : ℕ} (g : Cube d → Bool) (t w z : Cube d) : Finset (Cube d) :=
  Finset.univ.filter fun y => g y = g z ∧ g (tr y t) = g (tr z t) ∧
    g (tr y w) = g (tr z w)

theorem three_test_exit_gap {d b : ℕ} (g : Cube d → Bool) (t w : Cube d)
    (hcell : ∀ u z, b ≤ (tripleCell g t u z).card)
    (he : (exits (rising g t) w).Nonempty) : b ≤ (exits (rising g t) w).card := by
  classical
  obtain ⟨z, hz⟩ := he
  obtain ⟨hzA, hzw⟩ := Finset.mem_filter.mp hz
  obtain ⟨_, hz₀, hz₁⟩ := Finset.mem_filter.mp hzA
  have hm (u y : Cube d) (hy : y ∈ tripleCell g t u z) : y ∈ rising g t := by
    obtain ⟨_, h₀, h₁, _⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀.trans hz₀, h₁.trans hz₁⟩
  by_cases hw : g (tr z w) = false
  · have hnot : g (tr (tr z w) t) ≠ true :=
      fun h => hzw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, h⟩)
    apply (hcell (tr w t) z).trans (Finset.card_le_card ?_)
    intro y hy
    refine Finset.mem_filter.mpr ⟨hm _ _ hy, ?_⟩
    intro hyw
    have hh := (Finset.mem_filter.mp hy).2.2.2
    rw [tr_assoc, tr_assoc] at hh
    exact hnot (hh.symm.trans (Finset.mem_filter.mp hyw).2.2)
  · apply (hcell w z).trans (Finset.card_le_card ?_)
    intro y hy
    refine Finset.mem_filter.mpr ⟨hm _ _ hy, ?_⟩
    intro hyw
    exact hw ((Finset.mem_filter.mp hy).2.2.2.symm.trans (Finset.mem_filter.mp hyw).2.1)

def walk {d : ℕ} {I : Type} (v : I → Cube d) : Cube d → List I → Cube d
  | z, [] => z
  | z, i :: tail => walk v (tr z (v i)) tail

theorem escaping_label {d : ℕ} {I : Type} (A : Finset (Cube d)) (v : I → Cube d)
    (z : Cube d) (r : List I) (hz : z ∈ A) (hout : walk v z r ∉ A) :
    ∃ i ∈ r, (exits A (v i)).Nonempty := by
  induction r generalizing z with
  | nil => exact False.elim (hout hz)
  | cons i tail ih =>
    by_cases h : tr z (v i) ∈ A
    · obtain ⟨k, hk, he⟩ := ih (tr z (v i)) h hout
      exact ⟨k, List.mem_cons_of_mem _ hk, he⟩
    · exact ⟨i, List.mem_cons_self, z, Finset.mem_filter.mpr ⟨hz, h⟩⟩

theorem packing_le_nonperiods {d : ℕ} {I J : Type}
    (T : Finset I) (v : I → Cube d) (rows : Finset J) (r : J → List I)
    (hin : ∀ j ∈ rows, ∀ i ∈ r j, i ∈ T)
    (hd : ∀ j ∈ rows, ∀ k ∈ rows, ∀ i ∈ r j, i ∈ r k → j = k)
    (A : Finset (Cube d)) (z : Cube d) (hz : z ∈ A)
    (hout : ∀ j ∈ rows, walk v z (r j) ∉ A) :
    rows.card ≤ (T.filter fun i => (exits A (v i)).Nonempty).card := by
  classical
  let B := T.filter fun i => (exits A (v i)).Nonempty
  have hh (j : ↥rows) := escaping_label A v z (r j.val) hz (hout j.val j.property)
  choose c hc he using hh
  let F : ↥rows → ↥B := fun j =>
    ⟨c j, Finset.mem_filter.mpr ⟨hin j.val j.property _ (hc j), he j⟩⟩
  have hF : Function.Injective F := by
    intro j k hjk
    have e : c j = c k := congrArg Subtype.val hjk
    exact Subtype.ext (hd _ j.property _ k.property _ (hc j) (e ▸ hc k))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

theorem singleton_rising_budget {d b s : ℕ} {I J : Type} [DecidableEq I]
    (T : Finset I) (v : I → Cube d) (g : Cube d → Bool) (j : I)
    (rows : Finset J) (r : J → List I)
    (hin : ∀ k ∈ rows, ∀ i ∈ r k, i ∈ T)
    (hd : ∀ k ∈ rows, ∀ l ∈ rows, ∀ i ∈ r k, i ∈ r l → k = l)
    (z : Cube d) (hz : z ∈ rising g (v j))
    (hacc : ∀ k ∈ rows, g (walk v z (r k)) = true)
    (hcell : ∀ u x, b ≤ (tripleCell g (v j) u x).card)
    (hbudget : (∑ i ∈ T.erase j, (exits (rising g (v j)) (v i)).card) ≤
      (rising g (v j)).card * s) :
    (rows.card - 1) * b ≤ (rising g (v j)).card * s := by
  classical
  let A := rising g (v j)
  let E := fun i => exits A (v i)
  let B := T.filter fun i => (E i).Nonempty
  have hp : rows.card ≤ B.card :=
    packing_le_nonperiods T v rows r hin hd A z hz (by
      intro k hk hm
      have hh := (Finset.mem_filter.mp (show walk v z (r k) ∈ rising g (v j) from hm)).2.1
      rw [hacc k hk] at hh
      contradiction)
  have he : rows.card - 1 ≤ (B.erase j).card := by
    by_cases hj : j ∈ B
    · rw [Finset.card_erase_of_mem hj]
      omega
    · rw [Finset.erase_eq_of_notMem hj]
      omega
  calc
    _ ≤ (B.erase j).card * b := Nat.mul_le_mul_right _ he
    _ = ∑ _i ∈ B.erase j, b := by simp
    _ ≤ ∑ i ∈ B.erase j, (E i).card := by
      apply Finset.sum_le_sum
      intro i hi
      exact three_test_exit_gap g (v j) (v i) hcell
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
    _ ≤ ∑ i ∈ T.erase j, (E i).card := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hi
        exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hb).1⟩
      · intros
        omega
    _ ≤ _ := hbudget

end SyndromePacking



end Problem

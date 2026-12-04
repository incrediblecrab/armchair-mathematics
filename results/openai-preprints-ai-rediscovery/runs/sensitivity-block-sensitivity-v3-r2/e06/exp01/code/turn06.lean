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

namespace FCMin

noncomputable section

variable {I : Type}

def delta (B : Finset I) (f : (I → Bool) → Bool) (x : I → Bool) : Bool :=
  f (flip x B) != f x

def Degree : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | k + 1, f => ∀ B : Finset I, Degree k (delta B f)

theorem degree_false (k : ℕ) : Degree (I := I) k (fun _ => false) := by
  induction k with
  | zero => intro x y; rfl
  | succ k ih => intro B; exact ih

theorem degree_xor (k : ℕ) (f g : (I → Bool) → Bool)
    (hf : Degree k f) (hg : Degree k g) : Degree k (fun x => f x != g x) := by
  induction k generalizing f g with
  | zero =>
    intro x y
    rw [hf x y, hg x y]
  | succ k ih =>
    intro B
    have he : delta B (fun x => f x != g x) = fun x => delta B f x != delta B g x := by
      funext x
      unfold delta
      cases f (flip x B) <;> cases f x <;> cases g (flip x B) <;> cases g x <;> rfl
    rw [he]
    exact ih _ _ (hf B) (hg B)

def par {J : Type} (U : Finset J) (a : J → (I → Bool) → Bool) (x : I → Bool) : Bool :=
  decide ((∑ j ∈ U, (a j x).toNat) % 2 = 1)

theorem degree_par {J : Type} (k : ℕ) (a : J → (I → Bool) → Bool)
    (ha : ∀ j, Degree k (a j)) (U : Finset J) : Degree k (par U a) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    have he : par ∅ a = fun _ => false := by funext x; simp [par]
    rw [he]
    exact degree_false k
  | @insert j U hj ih =>
    have he : par (insert j U) a = fun x => a j x != par U a x := by
      funext x
      simp only [par, Finset.sum_insert hj]
      cases h : a j x <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_add]
      · cases h' : decide ((∑ t ∈ U, (a t x).toNat) % 2 = 1) <;> rfl
      · by_cases hr : (∑ t ∈ U, (a t x).toNat) % 2 = 1
        · have hs : (1 + ∑ t ∈ U, (a t x).toNat) % 2 ≠ 1 := by omega
          simp [hr, hs]
        · have hs : (1 + ∑ t ∈ U, (a t x).toNat) % 2 = 1 := by omega
          simp [hr, hs]
    rw [he]
    exact degree_xor k _ _ (ha j) ih

variable [Fintype I]

def supp (f : (I → Bool) → Bool) : Finset (I → Bool) :=
  Finset.univ.filter fun x => f x = true

theorem sum_bool {J : Type} [Fintype J] (a : J → Bool) :
    (∑ j, (a j).toNat) = (Finset.univ.filter fun j => a j = true).card := by
  classical
  have he (j : J) : (a j).toNat = if a j = true then 1 else 0 := by
    cases a j <;> rfl
  simp [he, Finset.sum_boole]

theorem sum_delta (f : (I → Bool) → Bool) (x : I → Bool) :
    (∑ i : I, (delta {i} f x).toNat) = sensitivityAt f x := by
  classical
  rw [sum_bool]
  unfold sensitivityAt
  congr 1
  apply Finset.filter_congr
  intro i _
  unfold delta
  cases f (flip x {i}) <;> cases f x <;> decide

theorem odd_degree (f : (I → Bool) → Bool) (hf : Degree 4 f) :
    Degree 3 (fun x => decide (sensitivityAt f x % 2 = 1)) := by
  have he : (fun x => decide (sensitivityAt f x % 2 = 1)) =
      par Finset.univ (fun i : I => delta {i} f) := by
    funext x
    simp [par, sum_delta]
  rw [he]
  exact degree_par _ _ (fun j => hf {j}) _

theorem odd_weight (f : (I → Bool) → Bool) :
    (supp (fun x => decide (sensitivityAt f x % 2 = 1))).card =
      ∑ x, sensitivityAt f x % 2 := by
  classical
  rw [← sum_bool]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : sensitivityAt f x % 2 = 1
  · simp [h]
  · have hh : sensitivityAt f x % 2 = 0 := by omega
    simp [hh]

end
end FCMin



end Problem

import Mathlib

open scoped BigOperators

namespace Problem

abbrev Cube (ι : Type*) := ι → Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

noncomputable def character {ι : Type*} (s : Finset ι) (x : Cube ι) : ℝ :=
  ∏ i ∈ s, sign (x i)

noncomputable def fourierCoeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact average (fun x => f x * character s x)

noncomputable def fourierDegree {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset ι => fourierCoeff f s ≠ 0)).sup Finset.card

def IsBoolean {α : Type*} (f : α → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 1

noncomputable def singletonSum {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  ∑ i, fourierCoeff f {i}

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ C * Real.sqrt (fourierDegree f)


private def stepFlip {ι : Type*} [DecidableEq ι] (x : Cube ι) (i : ι) : Cube ι :=
  Function.update x i (!(x i))

private noncomputable def cornerWeight {ι : Type*} [Fintype ι]
    (f : Cube ι → ℝ) (x : Cube ι) (S : Finset ι) : ℝ :=
  fourierCoeff f S * character S x

private noncomputable def cornerMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (x : Cube ι) (V : Finset ι) : ℝ :=
  ∑ S : Finset ι, if V ⊆ S then cornerWeight f x S else 0

private noncomputable def cornerLevel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (x : Cube ι) (r : ℕ) : ℝ :=
  ∑ S : Finset ι, if S.card = r then cornerWeight f x S else 0

private theorem corner_inversion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (x : Cube ι) :
    ∑ S : Finset ι, cornerWeight f x S = f x := by
  classical
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  have kernel (y : Cube ι) : ∑ S : Finset ι, character S y * character S x =
      if y = x then (Fintype.card (Cube ι) : ℝ) else 0 := by
    have he : ∑ S : Finset ι, character S y * character S x =
        ∏ i, (sign (y i) * sign (x i) + 1) := by
      simp [Finset.prod_add,character,Finset.prod_mul_distrib,hp]
    rw [he]
    by_cases h : y = x
    · subst y
      have h2 (i : ι) : sign (x i) * sign (x i) + 1 = 2 := by
        cases x i <;> norm_num [sign]
      simp [h2,Cube,Fintype.card_fun]
    · obtain ⟨i,hi⟩ : ∃ i, y i ≠ x i := by
        by_contra! hh
        exact h (funext hh)
      rw [if_neg h]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases ha : y i <;> cases hb : x i <;> simp_all [sign]
  have aux (I K : Fintype (Cube ι)) (g : Cube ι → ℝ) :
      @average _ I g = @average _ K g := by rw [Subsingleton.elim I K]
  have hcoeff (S : Finset ι) :
      fourierCoeff f S = average (fun y => f y * character S y) := by
    unfold fourierCoeff
    exact aux _ _ _
  have hw (S : Finset ι) : cornerWeight f x S =
      (Fintype.card (Cube ι) : ℝ)⁻¹ * ∑ y, f y * (character S y * character S x) := by
    simp [cornerWeight,hcoeff,average,mul_assoc,Finset.sum_mul]
  have hn : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by
    have : Nonempty (Cube ι) := ⟨fun _ => false⟩
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Cube ι) ≠ 0)
  simp_rw [hw]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum,kernel]
  simp [mul_ite,hn] <;> field_simp [hn]

private theorem corner_character_flip {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x : Cube ι) (i : ι) :
    character S (stepFlip x i) = if i ∈ S then -character S x else character S x := by
  have away (T : Finset ι) (h : i ∉ T) :
      character T (stepFlip x i) = character T x := by
    apply Finset.prod_congr rfl
    intro a ha
    have hne : a ≠ i := by rintro rfl; exact h ha
    simp [stepFlip,Function.update_of_ne hne]
  by_cases hi : i ∈ S
  · have hs (y : Cube ι) : character S y = sign (y i) * character (S.erase i) y := by
      simpa only [Finset.insert_erase hi] using (show
        character (insert i (S.erase i)) y = sign (y i) * character (S.erase i) y by
          simp [character])
    rw [if_pos hi,hs (stepFlip x i),hs x,away _ (Finset.notMem_erase _ _)]
    have hh : stepFlip x i i = !(x i) := Function.update_self _ _ _
    rw [hh]
    cases x i <;> simp [sign]
  · simpa [hi] using away S hi

private theorem corner_mass_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (x : Cube ι) (i : ι) (V : Finset ι) :
    cornerMass f (stepFlip x i) V = cornerMass f x V - 2 * cornerMass f x (insert i V) := by
  unfold cornerMass
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : V ⊆ S <;> by_cases hi : i ∈ S <;>
    simp [cornerWeight,corner_character_flip,Finset.insert_subset_iff,h,hi] <;> ring

private theorem corner_mass_one_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (x : Cube ι) (i : ι) :
    ∃ z : ℤ, cornerMass f x {i} = z := by
  have he (y : Cube ι) : cornerMass f y ∅ = f y := by
    simpa [cornerMass] using corner_inversion f y
  have hh : f (stepFlip x i) = f x - 2 * cornerMass f x {i} := by
    simpa only [he,Finset.insert_empty_eq] using corner_mass_flip f x i ∅
  rcases hf x with hx | hx <;> rcases hf (stepFlip x i) with hy | hy
  all_goals first
    | exact ⟨0, by norm_num <;> linarith⟩
    | exact ⟨1, by norm_num <;> linarith⟩
    | exact ⟨-1, by norm_num <;> linarith⟩

private theorem corner_mass_two_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (x : Cube ι) (V : Finset ι) (h : V.card = 2) :
    ∃ z : ℤ, 2 * cornerMass f x V = z := by
  obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp h
  have hh := corner_mass_flip f x a {b}
  obtain ⟨m,hm⟩ := corner_mass_one_int f hf x b
  obtain ⟨n,hn⟩ := corner_mass_one_int f hf (stepFlip x a) b
  exact ⟨m-n, by push_cast; linarith⟩

private theorem corner_mass_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (x : Cube ι) (r : ℕ) :
    ∑ V ∈ (Finset.univ : Finset ι).powersetCard r, cornerMass f x V =
      ∑ S : Finset ι, (S.card.choose r : ℝ) * cornerWeight f x S := by
  unfold cornerMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  have hh : ((Finset.univ : Finset ι).powersetCard r).filter (· ⊆ S) = S.powersetCard r := by
    ext T
    simp [Finset.mem_powersetCard,and_comm]
  rw [← Finset.sum_filter,hh]
  simp [Finset.card_powersetCard,nsmul_eq_mul]

private theorem corner_int_sum {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg : ∀ a ∈ s, ∃ z : ℤ, g a = z) : ∃ z : ℤ, ∑ a ∈ s, g a = z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨z,hz⟩ := hg a (by simp)
    obtain ⟨v,hv⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    exact ⟨z+v, by simp [ha,hz,hv]⟩

private theorem quintic_corner_ints {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hs : ∀ S : Finset ι, fourierCoeff f S ≠ 0 → S.card = 1 ∨ S.card = 3 ∨ S.card = 5)
    (x : Cube ι) :
    (∃ z : ℤ, 8 * cornerLevel f x 1 = z) ∧
    (∃ z : ℤ, 4 * cornerLevel f x 1 + 2 * cornerLevel f x 3 = z) := by
  obtain ⟨d,hd'⟩ := corner_int_sum ((Finset.univ : Finset ι).powersetCard 1)
    (cornerMass f x) (by
      intro V hV
      obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hV).2
      exact corner_mass_one_int f hf x a)
  rw [corner_mass_sum] at hd'
  have hd : ∑ S : Finset ι, (S.card : ℝ) * cornerWeight f x S = d := by simpa using hd'
  obtain ⟨v,hv⟩ := corner_int_sum ((Finset.univ : Finset ι).powersetCard 2)
    (fun V => 2 * cornerMass f x V) (fun V hV =>
      corner_mass_two_int f hf x V (Finset.mem_powersetCard.mp hV).2)
  rw [← Finset.mul_sum,corner_mass_sum,Finset.mul_sum] at hv
  obtain ⟨e,he⟩ : ∃ e : ℤ, f x = e := by
    rcases hf x with h | h
    · exact ⟨-1,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩
  have hi := (corner_inversion f x).trans he
  refine ⟨⟨15*e-7*d+v,?_⟩,⟨5*e-d,?_⟩⟩
  · push_cast
    rw [← hi,← hd,← hv]
    simp only [cornerLevel,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hz : fourierCoeff f S = 0
    · simp [cornerWeight,hz]
    · rcases hs S hz with h|h|h <;> norm_num [h,Nat.choose] <;> ring
  · push_cast
    rw [← hi,← hd]
    simp only [cornerLevel,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hz : fourierCoeff f S = 0
    · simp [cornerWeight,hz]
    · rcases hs S hz with h|h|h <;> norm_num [h] <;> ring



end Problem

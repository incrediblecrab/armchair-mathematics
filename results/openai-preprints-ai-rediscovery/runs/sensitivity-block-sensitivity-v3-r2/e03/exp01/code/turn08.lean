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

noncomputable def tsStar {I : Type} [Fintype I]
    (g : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => g (flip x {i}) ≠ g x

def tsRow {I : Type} {J : I → Type} (x : Sigma J → Bool) (i : I) : J i → Bool :=
  fun j => x ⟨i, j⟩

def tsComp {I : Type} {J : I → Type} (g : (I → Bool) → Bool)
    (f : ∀ i, (J i → Bool) → Bool) (x : Sigma J → Bool) : Bool :=
  g (fun i => f i (tsRow x i))

noncomputable def tsFiber {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter fun x => f x = b).sup (sensitivityAt f)

theorem ts_le_fiber {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : sensitivityAt f x ≤ tsFiber f (f x) := by
  classical
  unfold tsFiber
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

theorem ts_fiber_le {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (b : Bool) (k : ℕ)
    (h : ∀ x, f x = b → sensitivityAt f x ≤ k) : tsFiber f b ≤ k := by
  classical
  exact Finset.sup_le fun x hx => h x (Finset.mem_filter.mp hx).2

theorem ts_sens_comp {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (g : (I → Bool) → Bool) (f : ∀ i, (J i → Bool) → Bool)
    (x : Sigma J → Bool) :
    sensitivityAt (tsComp g f) x =
      ∑ i ∈ tsStar g (fun k => f k (tsRow x k)), sensitivityAt (f i) (tsRow x i) := by
  classical
  let z := fun k => f k (tsRow x k)
  have he : tsStar (tsComp g f) x =
      (tsStar g z).sigma (fun i => tsStar (f i) (tsRow x i)) := by
    ext ⟨i,j⟩
    let x' := flip x ({⟨i,j⟩} : Finset (Sigma J))
    let z' := fun k => f k (tsRow x' k)
    have hsame : tsRow x' i = flip (tsRow x i) {j} := by
      funext l
      simp [x', tsRow, flip]
    have hother (k : I) (hk : k ≠ i) : z' k = z k := by
      apply congrArg (f k)
      funext l
      have hn : (⟨k,l⟩ : Sigma J) ≠ ⟨i,j⟩ := fun e => hk (congrArg Sigma.fst e)
      simp [x', tsRow, flip, hn]
    rw [Finset.mem_sigma]
    simp only [tsStar, Finset.mem_filter, Finset.mem_univ, true_and]
    change (g z' ≠ g z) ↔
      (g (flip z {i}) ≠ g z) ∧ f i (flip (tsRow x i) {j}) ≠ z i
    have hz : z' i = f i (flip (tsRow x i) {j}) := congrArg (f i) hsame
    by_cases h : z' i = z i
    · have hzz : z' = z := by
        funext k
        by_cases hk : k = i
        · subst k
          exact h
        · exact hother k hk
      simp [← hz, hzz]
    · have hbit : z' i = !(z i) := by
        cases u : z' i <;> cases v : z i <;> simp_all
      have hzz : z' = flip z {i} := by
        funext k
        by_cases hk : k = i
        · subst k
          simpa [flip] using hbit
        · simpa [flip, hk] using hother k hk
      simpa only [← hz, ne_eq, not_false_eq_true, h, and_true] using
        (show (g z' ≠ g z) ↔ g (flip z {i}) ≠ g z by rw [hzz])
  simpa only [tsStar, sensitivityAt, Finset.card_sigma, z] using congrArg Finset.card he

theorem ts_comp_row_budget {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (g : (I → Bool) → Bool) (f : ∀ i, (J i → Bool) → Bool)
    (honto : ∀ i, Function.Surjective (f i)) (z : I → Bool) :
    (∑ i ∈ tsStar g z, tsFiber (f i) (z i)) ≤ tsFiber (tsComp g f) (g z) := by
  classical
  have hex (i : I) : ∃ v, f i v = z i ∧ tsFiber (f i) (z i) = sensitivityAt (f i) v := by
    obtain ⟨v, hv⟩ := honto i (z i)
    let T := Finset.univ.filter fun u => f i u = z i
    have hT : T.Nonempty := ⟨v, by simp [T, hv]⟩
    obtain ⟨y, hy, hm⟩ := T.exists_max_image (sensitivityAt (f i)) hT
    exact ⟨y, (Finset.mem_filter.mp hy).2, le_antisymm (Finset.sup_le hm) (Finset.le_sup hy)⟩
  choose r hr hs using hex
  let x : Sigma J → Bool := fun u => r u.1 u.2
  have hrows : (fun i => f i (tsRow x i)) = z := funext hr
  have he := ts_sens_comp g f x
  rw [hrows] at he
  calc
    _ = ∑ i ∈ tsStar g z, sensitivityAt (f i) (tsRow x i) :=
      Finset.sum_congr rfl fun i _ => hs i
    _ = sensitivityAt (tsComp g f) x := he.symm
    _ ≤ tsFiber (tsComp g f) (tsComp g f x) := ts_le_fiber _ _
    _ = _ := congrArg (tsFiber (tsComp g f)) (congrArg g hrows)

theorem ts_fiber_comp_exact {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (g : (I → Bool) → Bool) (f : ∀ i, (J i → Bool) → Bool)
    (honto : ∀ i, Function.Surjective (f i)) (b : Bool) :
    tsFiber (tsComp g f) b =
      (Finset.univ.filter fun z => g z = b).sup
        (fun z => ∑ i ∈ tsStar g z, tsFiber (f i) (z i)) := by
  classical
  apply le_antisymm
  · apply ts_fiber_le
    intro x hx
    let z := fun i => f i (tsRow x i)
    calc
      _ = ∑ i ∈ tsStar g z, sensitivityAt (f i) (tsRow x i) := ts_sens_comp g f x
      _ ≤ ∑ i ∈ tsStar g z, tsFiber (f i) (z i) :=
        Finset.sum_le_sum fun i _ => ts_le_fiber _ _
      _ ≤ _ := Finset.le_sup (f := fun u => ∑ i ∈ tsStar g u, tsFiber (f i) (u i))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hx⟩)
  · apply Finset.sup_le
    intro z hz
    have he : g z = b := (Finset.mem_filter.mp hz).2
    simpa only [he] using ts_comp_row_budget g f honto z



end Problem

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

def tsRow {I : Type} {J : I → Type} (x : Sigma J → Bool) (i : I) : J i → Bool :=
  fun j => x ⟨i, j⟩

def tsComp {I : Type} {J : I → Type} (g : (I → Bool) → Bool)
    (f : ∀ i, (J i → Bool) → Bool) (x : Sigma J → Bool) : Bool :=
  g (fun i => f i (tsRow x i))

noncomputable def tsFiber {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter fun x => f x = b).sup (sensitivityAt f)

def tsProduct {I : Type} [Fintype I] (f : (I → Bool) → Bool) : Prop :=
  ∀ x, blockSensitivityAt f x ≤ tsFiber f false * tsFiber f true

theorem ts_le_fiber {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : sensitivityAt f x ≤ tsFiber f (f x) := by
  classical
  unfold tsFiber
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

private theorem ts_union_budget {I : Type} [DecidableEq I] (D E : Finset I) (c : I → ℕ) :
    (∑ j ∈ D ∪ E, c j) ≤ (∑ j ∈ D, c j) + (∑ j ∈ E, c j) := by
  have hd : Disjoint D (E \ D) := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    exact (Finset.mem_sdiff.mp hk).2 hj
  have he : D ∪ E = D ∪ (E \ D) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [he, Finset.sum_union hd]
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.sdiff_subset : E \ D ⊆ E) (fun _ _ _ => Nat.zero_le _)) _

structure TsGate where
  vars : Type
  fin : Fintype vars
  run : (vars → Bool) → Bool

def tsLeaf : TsGate := ⟨Unit, inferInstance, fun x => x ()⟩

def tsNode (g : (Fin 4 → Bool) → Bool) (f : Fin 4 → TsGate) : TsGate :=
  letI : ∀ i, Fintype (f i).vars := fun i => (f i).fin
  ⟨Σ i, (f i).vars, inferInstance, tsComp g (fun i => (f i).run)⟩

inductive TsFormula : TsGate → Prop where
  | leaf : TsFormula tsLeaf
  | node (g : (Fin 4 → Bool) → Bool) (hg : Function.Surjective g)
      (f : Fin 4 → TsGate) (sub : ∀ i, TsFormula (f i)) : TsFormula (tsNode g f)

private theorem ts_leaf_product : @tsProduct tsLeaf.vars tsLeaf.fin tsLeaf.run := by
  classical
  let f : (Unit → Bool) → Bool := fun x => x ()
  change tsProduct f
  have hl (b : Bool) : 1 ≤ tsFiber f b := by
    have h := ts_le_fiber f (fun _ => b)
    have he : sensitivityAt f (fun _ => b) = 1 := by
      cases b <;> simp [f, sensitivityAt, flip]
    exact he ▸ h
  intro x
  have hb : blockSensitivityAt f x ≤ 1 := by
    unfold blockSensitivityAt
    apply Finset.sup_le
    intro S _
    split_ifs with hs
    · have hsub : S ⊆ {({()} : Finset Unit)} := by
        intro B hB
        apply Finset.mem_singleton.mpr
        obtain ⟨j, hj⟩ := (hs.2 B hB).1
        cases j
        ext i
        cases i
        simp [hj]
      simpa using Finset.card_le_card hsub
    · decide
  exact hb.trans (by simpa using Nat.mul_le_mul (hl false) (hl true))

theorem ts_formula_induction
    (closed4 : ∀ {J : Fin 4 → Type} [∀ i, Fintype (J i)]
      (g : (Fin 4 → Bool) → Bool) (f : ∀ i, (J i → Bool) → Bool),
      (∀ i, Function.Surjective (f i)) → (∀ i, tsProduct (f i)) → tsProduct (tsComp g f))
    {F : TsGate} (h : TsFormula F) :
    Function.Surjective F.run ∧ @tsProduct F.vars F.fin F.run := by
  induction h with
  | leaf =>
    exact ⟨fun b => ⟨fun _ => b, rfl⟩, ts_leaf_product⟩
  | node g hg f _ ih =>
    letI : ∀ i, Fintype (f i).vars := fun i => (f i).fin
    constructor
    · intro b
      obtain ⟨z, hz⟩ := hg b
      choose rows hrows using fun i => (ih i).1 (z i)
      refine ⟨fun u => rows u.1 u.2, ?_⟩
      change g (fun i => (f i).run (rows i)) = b
      rw [funext hrows, hz]
    · exact closed4 g (fun i => (f i).run) (fun i => (ih i).1) (fun i => (ih i).2)



end Problem

```lean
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
```

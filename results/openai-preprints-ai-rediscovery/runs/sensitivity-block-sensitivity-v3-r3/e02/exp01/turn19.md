```lean
namespace SaturatedStars

variable {I : Type} [Fintype I]

private noncomputable def hits (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

private theorem mem_hits {f : (I → Bool) → Bool} {x : I → Bool} {i : I} :
    i ∈ hits f x ↔ f (flip x {i}) ≠ f x := by
  classical
  simp [hits]

private theorem cap (f : (I → Bool) → Bool) (x : I → Bool) :
    (hits f x).card ≤ sensitivity f :=
  Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

-- T need not have a disjoint pairing. Every coordinate in T just needs
-- some mate in T forming a sensitive pair at x.
theorem saturated_pair_budget (f : (I → Bool) → Bool) (x : I → Bool)
    (S T : Finset I) (hdis : Disjoint T S) (hs : sensitivity f ≤ S.card)
    (hS : ∀ b ∈ S, f (flip x {b}) ≠ f x)
    (hT : ∀ i ∈ T, f (flip x {i}) = f x)
    (hp : ∀ i ∈ T, ∃ j ∈ T, i ≠ j ∧ f (flip x {i,j}) ≠ f x) :
    T.card ≤ S.card * (sensitivity f - 1) := by
  classical
  let D (b : I) := (hits f (flip x {b})).erase b
  have per (b : I) (hb : b ∈ S) : (D b).card ≤ sensitivity f - 1 := by
    have twice : flip (flip x {b}) {b} = x := by
      funext a
      by_cases he : a = b <;> simp [flip,he]
    have hb' : b ∈ hits f (flip x {b}) := by
      apply mem_hits.mpr
      rw [twice]
      exact Ne.symm (hS b hb)
    simpa [D, Finset.card_erase_of_mem hb'] using
      Nat.sub_le_sub_right (cap f (flip x {b})) 1
  have cover : T ⊆ S.biUnion D := by
    intro i hi
    obtain ⟨j,hj,hij,hpair⟩ := hp i hi
    by_contra hn
    have same (b : I) (hb : b ∈ S) :
        f (flip (flip x {b}) {i}) = f (flip x {b}) := by
      by_contra hdiff
      have hib : i ≠ b := by
        intro he
        subst b
        exact Finset.disjoint_left.mp hdis hi hb
      exact hn (Finset.mem_biUnion.mpr ⟨b,hb,
        Finset.mem_erase.mpr ⟨hib,mem_hits.mpr hdiff⟩⟩)
    have sub : insert j S ⊆ hits f (flip x {i}) := by
      intro b hb
      apply mem_hits.mpr
      rcases Finset.mem_insert.mp hb with he | hb
      · subst b
        have hflip : flip (flip x {i}) {j} = flip x {i,j} := by
          funext a
          by_cases h₁ : a = i
          · subst a
            simp [flip,hij]
          · by_cases h₂ : a = j <;> simp [flip,h₁,h₂]
        rw [hflip,hT i hi]
        exact hpair
      · have comm : flip (flip x {i}) {b} = flip (flip x {b}) {i} := by
          funext a
          by_cases h₁ : a = i <;> by_cases h₂ : a = b <;> simp [flip,h₁,h₂]
        rw [comm,same b hb,hT i hi]
        exact hS b hb
    have bad := (Finset.card_le_card sub).trans (cap f (flip x {i}))
    rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hdis hj)] at bad
    omega
  calc
    T.card ≤ (S.biUnion D).card := Finset.card_le_card cover
    _ ≤ ∑ b ∈ S, (D b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ S, (sensitivity f - 1) := Finset.sum_le_sum per
    _ = _ := by simp

-- A genuine global coloring, not a feasible marginal assignment. Each
-- three-coordinate row has exactly two opposite accepting vertices.
private def row (a b c : Bool) := (a && !b && !c) || (!a && b && c)

private def tab (x : Fin 9 → Bool) :=
  row (x 0) (x 1) (x 2) || row (x 3) (x 4) (x 5) || row (x 6) (x 7) (x 8)

private def toggle (x : Fin 9 → Bool) (i : Fin 9) : Fin 9 → Bool :=
  fun j => if j = i then !(x j) else x j

private def count (x : Fin 9 → Bool) :=
  (Finset.univ.filter fun i => tab (toggle x i) ≠ tab x).card

private theorem count_eq (x : Fin 9 → Bool) : sensitivityAt tab x = count x := by
  classical
  have he (i : Fin 9) : flip x {i} = toggle x i := by
    funext j
    simp [flip,toggle]
  simp only [sensitivityAt,count,he]

private def blocks : Finset (Finset (Fin 9)) :=
  {{0},{1,2},{3},{4,5},{6},{7,8}}

private def mask (B : Finset (Fin 9)) (i : Fin 9) : Bool := decide (i ∈ B)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem table_cap : ∀ a b c d e g h i j : Bool,
    count ![a,b,c,d,e,g,h,i,j] ≤ 3 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem six_check :
    (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
    (∀ B ∈ blocks, B.Nonempty ∧ tab (mask B) ≠ false) := by decide

theorem attained_three_six :
    ∃ f : (Fin 9 → Bool) → Bool, sensitivity f = 3 ∧ 6 ≤ blockSensitivity f := by
  classical
  let z : Fin 9 → Bool := fun _ => false
  have hz : sensitivityAt tab z = 3 := (count_eq z).trans (by decide)
  refine ⟨tab,le_antisymm ?_ ?_,?_⟩
  · unfold sensitivity
    apply Finset.sup_le
    intro x _
    rw [count_eq]
    have he : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8] := by
      funext i
      fin_cases i <;> rfl
    exact (congrArg count he).le.trans (table_cap _ _ _ _ _ _ _ _ _)
  · rw [← hz]
    exact Finset.le_sup (f := sensitivityAt tab) (Finset.mem_univ z)
  · have pin (B : Finset (Fin 9)) (hb : B ∈ blocks) :
        B.Nonempty ∧ tab (flip z B) ≠ tab z := by
      have he : flip z B = mask B := by
        funext i
        by_cases hi : i ∈ B <;> simp [flip,z,mask,hi]
      rw [he]
      exact six_check.2 B hb
    calc
      6 = blocks.card := by decide
      _ ≤ blockSensitivityAt tab z := by
        unfold blockSensitivityAt
        refine Finset.le_sup_of_le (Finset.mem_univ blocks) ?_
        rw [if_pos ⟨six_check.1,pin⟩]
      _ ≤ blockSensitivity tab :=
        Finset.le_sup (f := blockSensitivityAt tab) (Finset.mem_univ z)

end SaturatedStars
```

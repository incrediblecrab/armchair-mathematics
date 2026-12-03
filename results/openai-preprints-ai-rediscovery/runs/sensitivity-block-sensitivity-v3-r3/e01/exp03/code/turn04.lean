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


namespace FiniteTest

theorem shrink {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (B : Finset I) (hb : f (flip x B) ≠ f x) :
    ∃ A ⊆ B, f (flip x A) ≠ f x ∧ A.card ≤ sensitivity f := by
  classical
  induction B using Finset.strongInductionOn
  rename_i B ih
  by_cases h : ∃ A ⊂ B, f (flip x A) ≠ f x
  · obtain ⟨A, hA, ha⟩ := h
    obtain ⟨D, hD, hd, hn⟩ := ih A hA ha
    exact ⟨D, fun _ hi => hA.1 (hD hi), hd, hn⟩
  · refine ⟨B, fun _ hi => hi, hb, ?_⟩
    calc
      B.card ≤ sensitivityAt f (flip x B) := by
        apply Finset.card_le_card
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have he : flip (flip x B) {i} = flip x (B.erase i) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [flip, hi]
          · simp [flip, hj]
        have hv : f (flip x (B.erase i)) = f x := by
          by_contra hv
          exact h ⟨_, Finset.erase_ssubset hi, hv⟩
        rw [he, hv]
        exact Ne.symm hb
      _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)

noncomputable def wire {I J : Type} (x : I → Bool) (U : Finset I)
    (e : ↥U ↪ J) (y : J → Bool) : I → Bool :=
  fun i => if hi : i ∈ U then (if y (e ⟨i, hi⟩) then !(x i) else x i) else x i

theorem wire_hit {I J : Type} (x : I → Bool) (U : Finset I)
    (e : ↥U ↪ J) (y : J → Bool) (k : ↥U) :
    wire x U e (flip y {e k}) = flip (wire x U e y) {k.val} := by
  classical
  funext i
  by_cases hu : i ∈ U
  · by_cases hi : i = k.val
    · subst i
      cases h : y (e k) <;> simp [wire, flip, k.property, h]
    · have he : e ⟨i, hu⟩ ≠ e k := fun hh => hi (congrArg Subtype.val (e.injective hh))
      simp [wire, flip, hu, he, hi]
  · have hi : i ≠ k.val := by rintro rfl; exact hu k.property
    simp [wire, flip, hu, hi]

theorem wire_miss {I J : Type} (x : I → Bool) (U : Finset I)
    (e : ↥U ↪ J) (y : J → Bool) (q : J) (hq : ¬ ∃ k, e k = q) :
    wire x U e (flip y {q}) = wire x U e y := by
  classical
  funext i
  by_cases hi : i ∈ U
  · have he : e ⟨i, hi⟩ ≠ q := fun hh => hq ⟨_, hh⟩
    simp [wire, hi, flip, he]
  · simp [wire, hi]

theorem wire_sensitivity {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (c : Bool → Bool) (x : I → Bool)
    (U : Finset I) (e : ↥U ↪ J) :
    sensitivity (fun y => c (f (wire x U e y))) ≤ sensitivity f := by
  classical
  apply Finset.sup_le
  intro y _
  let good := (Finset.univ : Finset ↥U).filter fun k =>
    f (flip (wire x U e y) {k.val}) ≠ f (wire x U e y)
  calc
    sensitivityAt (fun z => c (f (wire x U e z))) y ≤ (good.map e).card := by
      apply Finset.card_le_card
      intro q hq
      have hbad : c (f (wire x U e (flip y {q}))) ≠ c (f (wire x U e y)) :=
        (Finset.mem_filter.mp hq).2
      by_cases he : ∃ k, e k = q
      · obtain ⟨k, rfl⟩ := he
        refine Finset.mem_map.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [wire_hit] at hbad
        exact fun hh => hbad (congrArg c hh)
      · exact False.elim (hbad (by rw [wire_miss x U e y q he]))
    _ = (good.map (Function.Embedding.subtype (fun i => i ∈ U))).card := by simp
    _ ≤ sensitivityAt f (wire x U e y) := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)

def row {m d : ℕ} (a : Fin m) : Finset (Fin m × Fin d) :=
  Finset.univ.filter fun q => q.1 = a

def feasible (d m : ℕ) : Prop :=
  ∃ g : (Fin m × Fin d → Bool) → Bool, sensitivity g ≤ d ∧
    g (fun _ => false) = false ∧
    ∀ a, g (flip (fun _ => false) (row a)) = true

theorem pad {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    {d m : ℕ} (hs : sensitivity f ≤ d) (B : Fin m → Finset I)
    (hd : Pairwise fun a b => Disjoint (B a) (B b))
    (hsmall : ∀ a, (B a).card ≤ d) (hb : ∀ a, f (flip x (B a)) ≠ f x) :
    feasible d m := by
  classical
  let U := Finset.univ.biUnion B
  have hmem (k : ↥U) : ∃ a, k.val ∈ B a := by
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp k.property
    exact ⟨a, ha⟩
  let owner (k : ↥U) := Classical.choose (hmem k)
  have ho (k : ↥U) : k.val ∈ B (owner k) := Classical.choose_spec (hmem k)
  have howner (k : ↥U) (a : Fin m) : owner k = a ↔ k.val ∈ B a := by
    constructor
    · rintro rfl
      exact ho k
    · intro ha
      by_contra hn
      exact Finset.disjoint_left.mp (hd hn) (ho k) ha
  let slot (a : Fin m) (k : ↥(B a)) : Fin d :=
    Fin.castLE (by simpa using hsmall a) (Fintype.equivFin ↥(B a) k)
  have hslot (a : Fin m) : Function.Injective (slot a) := by
    intro p q hp
    apply (Fintype.equivFin ↥(B a)).injective
    apply Fin.ext
    exact congrArg Fin.val hp
  have aux {a b : Fin m} {i j : I} (hi : i ∈ B a) (hj : j ∈ B b)
      (hab : a = b) (hc : slot a ⟨i, hi⟩ = slot b ⟨j, hj⟩) : i = j := by
    subst b
    exact congrArg Subtype.val (hslot a hc)
  let e : ↥U ↪ Fin m × Fin d :=
    ⟨fun k => (owner k, slot (owner k) ⟨k.val, ho k⟩),
     fun u v h => Subtype.ext (aux (ho u) (ho v) (congrArg Prod.fst h) (congrArg Prod.snd h))⟩
  have hz : wire x U e (fun _ => false) = x := by
    funext i
    by_cases hi : i ∈ U <;> simp [wire, hi]
  have hr (a : Fin m) :
      wire x U e (flip (fun _ => false) (row a)) = flip x (B a) := by
    funext i
    by_cases hi : i ∈ U
    · by_cases ha : i ∈ B a
      · have he := (howner ⟨i, hi⟩ a).2 ha
        simp [wire, hi, flip, row, e, he, ha]
      · have he := mt (howner ⟨i, hi⟩ a).1 ha
        simp [wire, hi, flip, row, e, he, ha]
    · have ha : i ∉ B a := fun hh => hi (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hh⟩)
      simp [wire, hi, flip, ha]
  let c (b : Bool) := decide (b ≠ f x)
  exact ⟨fun y => c (f (wire x U e y)), (wire_sensitivity f c x U e).trans hs,
    by simp [hz, c], fun a => by simp [hr a, c, hb a]⟩

theorem attain {α : Type} [Fintype α] [Nonempty α] (v : α → ℕ) {m : ℕ}
    (h : m ≤ Finset.univ.sup v) : ∃ a, m ≤ v a := by
  by_contra! hn
  have hp := hn (Classical.arbitrary α)
  have hle : Finset.univ.sup v ≤ m - 1 :=
    Finset.sup_le fun a _ => by have := hn a; omega
  omega

theorem finite_test {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    {d m : ℕ} (hm : 0 < m) (hs : sensitivity f ≤ d) (hb : m ≤ blockSensitivity f) :
    feasible d m := by
  classical
  obtain ⟨x, hx⟩ := attain (blockSensitivityAt f) hb
  unfold blockSensitivityAt at hx
  obtain ⟨blocks, hblocks⟩ := attain _ hx
  dsimp only at hblocks
  split at hblocks
  next hh =>
    let enum : Fin m ↪ ↥blocks :=
      ⟨fun j => (Fintype.equivFin ↥blocks).symm (Fin.castLE (by simpa using hblocks) j),
       by
        intro a b he
        apply Fin.ext
        exact congrArg Fin.val ((Fintype.equivFin ↥blocks).symm.injective he)⟩
    let D (j : Fin m) : Finset I := (enum j).val
    have hD (j : Fin m) : D j ∈ blocks := (enum j).property
    choose B hsub hsens hsize using fun j => shrink f x (D j) (hh.2 _ (hD j)).2
    apply pad f x hs B _ (fun j => (hsize j).trans hs) hsens
    intro a b hab
    have hne : D a ≠ D b := fun he => hab (enum.injective (Subtype.ext he))
    exact Finset.disjoint_left.mpr fun hi hj =>
      Finset.disjoint_left.mp (hh.1 _ (hD a) _ (hD b) hne) (hsub a hi) (hsub b hj)
  next => omega

end FiniteTest



end Problem

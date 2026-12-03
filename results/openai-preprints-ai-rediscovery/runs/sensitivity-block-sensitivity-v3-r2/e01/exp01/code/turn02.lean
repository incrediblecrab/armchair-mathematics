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


structure PackingAt {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (K : Type) where
  blocks : K → Finset I
  inhabitedBlock : ∀ k, (blocks k).Nonempty
  separate : ∀ k l, k ≠ l → Disjoint (blocks k) (blocks l)
  sensitiveBlock : ∀ k, f (flip x (blocks k)) ≠ f x

theorem PackingAt.card_le {I K : Type} [Fintype I] [Fintype K]
    {f : (I → Bool) → Bool} {x : I → Bool} (p : PackingAt f x K) :
    Fintype.card K ≤ blockSensitivityAt f x := by
  classical
  have inj : Function.Injective p.blocks := by
    intro k l e
    by_contra h
    obtain ⟨i, hi⟩ := p.inhabitedBlock k
    exact Finset.disjoint_left.mp (p.separate k l h) hi (e ▸ hi)
  let S := Finset.univ.image p.blocks
  have ok : (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ S, B.Nonempty ∧ f (flip x B) ≠ f x) := by
    constructor
    · intro A hA B hB hAB
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hB
      exact p.separate k l (fun e => hAB (congrArg p.blocks e))
    · intro B hB
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB
      exact ⟨p.inhabitedBlock k, p.sensitiveBlock k⟩
  let score := fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0
  change Fintype.card K ≤ Finset.univ.sup score
  calc
    Fintype.card K = S.card := by
      simp [S, Finset.card_image_of_injective _ inj]
    _ = score S := (if_pos ok).symm
    _ ≤ _ := Finset.le_sup (f := score) (Finset.mem_univ S)

def packedComp {I J : Type} (f : (I → Bool) → Bool)
    (h : (J → Bool) → Bool) (z : I × J → Bool) : Bool :=
  f (fun i => h (fun j => z (i, j)))

noncomputable def rowLift {I J : Type} [Fintype I] [Fintype J]
    (A : Finset I) (B : I → Finset J) : Finset (I × J) := by
  classical
  exact Finset.univ.filter (fun p => p.1 ∈ A ∧ p.2 ∈ B p.1)

theorem rowLift_sensitive {I J : Type} [Fintype I] [Fintype J]
    {f : (I → Bool) → Bool} {h : (J → Bool) → Bool}
    (hz : h (fun _ => false) = false) {A : Finset I} {B : I → Finset J}
    (ha : f (flip (fun _ => false) A) ≠ f (fun _ => false))
    (hb : ∀ i ∈ A, h (flip (fun _ => false) (B i)) ≠ h (fun _ => false)) :
    packedComp f h (flip (fun _ => false) (rowLift A B)) ≠
      packedComp f h (fun _ => false) := by
  classical
  have rows : (fun i => h (fun j =>
      flip (fun _ => false) (rowLift A B) (i, j))) = flip (fun _ => false) A := by
    funext i
    by_cases hi : i ∈ A
    · have e : (fun j => flip (fun _ => false) (rowLift A B) (i, j)) =
          flip (fun _ => false) (B i) := by
        funext j
        simp [flip, rowLift, hi]
      have ne := hb i hi
      have ht : h (flip (fun _ => false) (B i)) = true := by
        cases v : h (flip (fun _ => false) (B i)) <;> simp_all
      change h _ = _
      rw [e, ht]
      simp [flip, hi]
    · have e : (fun j => flip (fun _ => false) (rowLift A B) (i, j)) =
          (fun _ => false) := by
        funext j
        simp [flip, rowLift, hi]
      change h _ = _
      rw [e, hz]
      simp [flip, hi]
  unfold packedComp
  rw [rows]
  simpa only [hz] using ha

noncomputable def PackingAt.product {I J K L : Type} [Fintype I] [Fintype J]
    {f : (I → Bool) → Bool} {h : (J → Bool) → Bool}
    (p : PackingAt f (fun _ => false) K) (r : PackingAt h (fun _ => false) L)
    (hz : h (fun _ => false) = false) :
    PackingAt (packedComp f h) (fun _ => false) (K × L) := by
  classical
  refine {
    blocks := fun k => rowLift (p.blocks k.1) (fun _ => r.blocks k.2)
    inhabitedBlock := ?_
    separate := ?_
    sensitiveBlock := ?_ }
  · intro k
    obtain ⟨i, hi⟩ := p.inhabitedBlock k.1
    obtain ⟨j, hj⟩ := r.inhabitedBlock k.2
    exact ⟨(i, j), by simp [rowLift, hi, hj]⟩
  · intro k l hkl
    apply Finset.disjoint_left.mpr
    rintro ⟨i, j⟩ h1 h2
    simp [rowLift] at h1 h2
    by_cases e : k.1 = l.1
    · have hne : k.2 ≠ l.2 := fun ee => hkl (Prod.ext e ee)
      exact Finset.disjoint_left.mp (r.separate _ _ hne) h1.2 h2.2
    · exact Finset.disjoint_left.mp (p.separate _ _ e) h1.1 h2.1
  · intro k
    exact rowLift_sensitive hz (p.sensitiveBlock k.1) (fun _ _ => r.sensitiveBlock k.2)

noncomputable def PackingAt.liftSlots {I J K D L : Type} [Fintype I] [Fintype J]
    {f : (I → Bool) → Bool} {h : (J → Bool) → Bool}
    (A : K → Finset I) (hne : ∀ k, (A k).Nonempty)
    (hs : ∀ k, f (flip (fun _ => false) (A k)) ≠ f (fun _ => false))
    (slot : I → K → D)
    (distinct : ∀ i k k', i ∈ A k → i ∈ A k' → slot i k = slot i k' → k = k')
    (r : PackingAt h (fun _ => false) (D × L)) (hz : h (fun _ => false) = false) :
    PackingAt (packedComp f h) (fun _ => false) (K × L) := by
  classical
  refine {
    blocks := fun k => rowLift (A k.1) (fun i => r.blocks (slot i k.1, k.2))
    inhabitedBlock := ?_
    separate := ?_
    sensitiveBlock := ?_ }
  · intro k
    obtain ⟨i, hi⟩ := hne k.1
    obtain ⟨j, hj⟩ := r.inhabitedBlock (slot i k.1, k.2)
    exact ⟨(i, j), by simp [rowLift, hi, hj]⟩
  · intro k l hkl
    apply Finset.disjoint_left.mpr
    rintro ⟨i, j⟩ h1 h2
    simp [rowLift] at h1 h2
    apply Finset.disjoint_left.mp (r.separate _ _ ?_) h1.2 h2.2
    intro e
    exact hkl (Prod.ext (distinct i _ _ h1.1 h2.1 (congrArg Prod.fst e))
      (congrArg Prod.snd e))
  · intro k
    exact rowLift_sensitive hz (hs k.1) (fun i _ => r.sensitiveBlock (slot i k.1, k.2))

theorem sensitivity_packedComp {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (h : (J → Bool) → Bool) :
    sensitivity (packedComp f h) ≤ sensitivity f * sensitivity h := by
  classical
  apply Finset.sup_le
  intro z _
  let y := fun i => h (fun j => z (i,j))
  let A := Finset.univ.filter (fun i => f (flip y {i}) ≠ f y)
  let D := fun i => Finset.univ.filter
    (fun j => h (flip (fun b => z (i,b)) {j}) ≠ y i)
  let E := Finset.univ.filter (fun p => packedComp f h (flip z {p}) ≠ packedComp f h z)
  have incl : E ⊆ A.biUnion (fun i => (D i).image (Prod.mk i)) := by
    rintro ⟨i,j⟩ hij
    have hp := (Finset.mem_filter.mp hij).2
    change f (fun a => h (fun b => flip z {(i,j)} (a,b))) ≠ f y at hp
    have same : (fun b => flip z {(i,j)} (i,b)) = flip (fun b => z (i,b)) {j} := by
      funext b
      simp [flip]
    have other (a : I) (ha : a ≠ i) :
        (fun b => flip z {(i,j)} (a,b)) = (fun b => z (a,b)) := by
      funext b
      simp [flip, Prod.ext_iff, ha]
    have ne : h (flip (fun b => z (i,b)) {j}) ≠ y i := by
      intro he
      apply hp
      apply congrArg f
      funext a
      by_cases e : a = i
      · subst a
        simpa only [same] using he
      · simp only [other a e, y]
    have toggle : h (flip (fun b => z (i,b)) {j}) = !(y i) := by
      cases v : h (flip (fun b => z (i,b)) {j}) <;> cases w : y i <;> simp_all
    have rows : (fun a => h (fun b => flip z {(i,j)} (a,b))) = flip y {i} := by
      funext a
      by_cases e : a = i
      · subst a
        simpa [same, flip] using toggle
      · simp [other a e, flip, e, y]
    rw [rows] at hp
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩,
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩, rfl⟩⟩
  change E.card ≤ sensitivity f * sensitivity h
  calc
    E.card ≤ _ := Finset.card_le_card incl
    _ ≤ ∑ i ∈ A, ((D i).image (Prod.mk i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ A, sensitivity h := Finset.sum_le_sum fun i _ =>
      Finset.card_image_le.trans (show (D i).card ≤ sensitivity h from
        Finset.le_sup (f := sensitivityAt h) (Finset.mem_univ (fun b => z (i,b))))
    _ = A.card * sensitivity h := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ y))



end Problem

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

def wRows {I J : Type} (g : (J → Bool) → Bool) (x : I × J → Bool) : I → Bool :=
  fun i => g (fun j => x (i, j))

def wComp {I J : Type} (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    (I × J → Bool) → Bool :=
  fun x => f (wRows g x)

def wPacking {I : Type} (f : (I → Bool) → Bool) (t : ℕ) : Prop :=
  ∃ B : Fin t → I → Bool, (∀ p, f (B p) = true) ∧
    ∀ i p q, B p i = true → B q i = true → p = q

def wSlots {I : Type} (f : (I → Bool) → Bool) (m d : ℕ) : Prop :=
  ∃ (A : Fin m → I → Bool) (slot : I → Fin m → Fin d),
    (∀ p, f (A p) = true) ∧
    ∀ i p q, A p i = true → A q i = true → slot i p = slot i q → p = q

theorem wPacking_comp {I J : Type} {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
    {m d t b : ℕ} (hA : wSlots f m d) (hB : wPacking g t)
    (hg : g (fun _ => false) = false) (hb : b * d ≤ t) :
    wPacking (wComp f g) (b * m) := by
  classical
  obtain ⟨A, slot, ha, hs⟩ := hA
  obtain ⟨B, hp, hu⟩ := hB
  let batch : Fin (b * m) ≃ Fin b × Fin m := finProdFinEquiv.symm
  let ix : Fin b × Fin d ↪ Fin t :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hb)
  let C (z : Fin (b * m)) (ij : I × J) : Bool :=
    A (batch z).2 ij.1 && B (ix ((batch z).1, slot ij.1 (batch z).2)) ij.2
  refine ⟨C, ?_, ?_⟩
  · intro z
    have hr : wRows g (C z) = A (batch z).2 := by
      funext i
      change g (fun j => A (batch z).2 i && B (ix ((batch z).1, slot i (batch z).2)) j) =
        A (batch z).2 i
      cases h : A (batch z).2 i with
      | false => simpa [h] using hg
      | true => simpa [h] using hp (ix ((batch z).1, slot i (batch z).2))
    simpa only [wComp, hr] using ha (batch z).2
  · rintro ⟨i,j⟩ z z' hz hz'
    change (_ && _) = true at hz hz'
    obtain ⟨az, bz⟩ := Bool.and_eq_true_iff.mp hz
    obtain ⟨az', bz'⟩ := Bool.and_eq_true_iff.mp hz'
    have he := ix.injective (hu j _ _ bz bz')
    have h₁ := congrArg (fun p : Fin b × Fin d => p.1) he
    have h₂ := congrArg (fun p : Fin b × Fin d => p.2) he
    exact batch.injective (Prod.ext h₁ (hs i _ _ az az' h₂))

noncomputable def wSupport {I : Type} [Fintype I] (y : I → Bool) : Finset I :=
  Finset.univ.filter fun i => y i = true

theorem wPacking_le_bs {I : Type} [Fintype I] {f : (I → Bool) → Bool} {t : ℕ}
    (h0 : f (fun _ => false) = false) (hp : wPacking f t) :
    t ≤ blockSensitivity f := by
  classical
  obtain ⟨B, hB, hu⟩ := hp
  have hm (p : Fin t) (i : I) : i ∈ wSupport (B p) ↔ B p i = true := by
    simp [wSupport]
  have hn (p : Fin t) : (wSupport (B p)).Nonempty := by
    by_contra h
    have he : B p = fun _ => false := by
      funext i
      cases hi : B p i with
      | false => rfl
      | true => exact (h ⟨i, (hm p i).2 hi⟩).elim
    have hh := hB p
    rw [he, h0] at hh
    contradiction
  let emb : Fin t ↪ Finset I :=
    ⟨fun p => wSupport (B p), by
      intro p q he
      change wSupport (B p) = wSupport (B q) at he
      obtain ⟨i, hi⟩ := hn p
      exact hu i p q ((hm p i).1 hi) ((hm q i).1 (by rwa [← he]))⟩
  let U := Finset.univ.map emb
  have hd : ∀ A ∈ U, ∀ D ∈ U, A ≠ D → Disjoint A D := by
    intro A hA D hD hne
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hD
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact hne (congrArg emb (hu i p q ((hm p i).1 hi) ((hm q i).1 hj)))
  have ht : ∀ A ∈ U, A.Nonempty ∧ f (flip (fun _ => false) A) ≠ f (fun _ => false) := by
    intro A hA
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hA
    have he : flip (fun _ => false) (emb p) = B p := by
      funext i
      change (if i ∈ wSupport (B p) then !false else false) = B p i
      cases hi : B p i <;> simp [hm, hi]
    exact ⟨hn p, by rw [he, hB, h0]; decide⟩
  calc
    t = U.card := by simp [U]
    _ ≤ blockSensitivityAt f (fun _ => false) := by
      unfold blockSensitivityAt
      refine le_trans ?_ (Finset.le_sup (Finset.mem_univ U))
      rw [if_pos (And.intro hd ht)]
    _ ≤ blockSensitivity f := Finset.le_sup (Finset.mem_univ _)

def wRename {I J : Type} (e : I ≃ J) (f : (I → Bool) → Bool) :
    (J → Bool) → Bool := fun x => f (fun i => x (e i))

theorem wPacking_rename {I J : Type} (e : I ≃ J) {f : (I → Bool) → Bool}
    {t : ℕ} (hp : wPacking f t) : wPacking (wRename e f) t := by
  obtain ⟨B,hB,hu⟩ := hp
  refine ⟨fun p j => B p (e.symm j), ?_, fun j => hu (e.symm j)⟩
  intro p
  simpa [wRename] using hB p

theorem sensitivityAt_wRename {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (f : (I → Bool) → Bool) (x : J → Bool) :
    sensitivityAt (wRename e f) x = sensitivityAt f (fun i => x (e i)) := by
  classical
  have hs (i : I) : (fun a => flip x {e i} (e a)) =
      flip (fun a => x (e a)) {i} := by
    funext a
    simp [flip]
  have he (i : I) : (wRename e f (flip x {e i}) ≠ wRename e f x) ↔
      f (flip (fun a => x (e a)) {i}) ≠ f (fun a => x (e a)) := by
    unfold wRename
    rw [hs]
  unfold sensitivityAt
  symm
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he i).2 (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact e.injective hij
  · intro j hj
    obtain ⟨i,rfl⟩ := e.surjective j
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he i).1 (Finset.mem_filter.mp hj).2⟩,
      rfl⟩

noncomputable def wSeed (n : ℕ) (x : Fin n → Bool) : Bool := decide (∃ i, x i = true)

theorem wPacking_seed (n : ℕ) : wPacking (wSeed n) n := by
  classical
  refine ⟨fun p i => decide (i = p), ?_, ?_⟩
  · intro p
    apply decide_eq_true
    exact ⟨p, by simp⟩
  · intro i p q hp hq
    exact (of_decide_eq_true hp).symm.trans (of_decide_eq_true hq)

theorem sensitivityAt_seed_le (n : ℕ) (x : Fin n → Bool) :
    sensitivityAt (wSeed n) x ≤ n := by
  unfold sensitivityAt
  simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin n)))
    (fun i => wSeed n (flip x {i}) ≠ wSeed n x)



end Problem

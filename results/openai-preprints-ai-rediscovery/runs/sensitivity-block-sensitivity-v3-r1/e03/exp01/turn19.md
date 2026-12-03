```lean
namespace FracOR

noncomputable def copies {I : Type} {t : ℕ} (f : (I → Bool) → Bool)
    (z : Fin t × I → Bool) : Bool := by
  classical
  exact decide (∃ a, f (fun i => z (a,i)) = true)

theorem copies_true {I : Type} {t : ℕ} (f : (I → Bool) → Bool)
    (z : Fin t × I → Bool) :
    copies f z = true ↔ ∃ a, f (fun i => z (a,i)) = true := by
  classical
  simp [copies]

theorem copies_sens {I : Type} [Fintype I] (t : ℕ)
    (f : (I → Bool) → Bool) {u v : ℕ}
    (lo : ∀ x, f x = false → sensitivityAt f x ≤ u)
    (hi : ∀ x, f x = true → sensitivityAt f x ≤ v) :
    sensitivity (copies (t := t) f) ≤ max (t*u) v := by
  classical
  unfold sensitivity
  apply Finset.sup_le
  intro z _
  let Y (a : Fin t) := fun i : I => z (a,i)
  let V (a : Fin t) := Finset.univ.filter fun i => f (flip (Y a) {i}) ≠ f (Y a)
  let T (a : Fin t) := (V a).image (Prod.mk a)
  let E := Finset.univ.filter fun p => copies f (flip z {p}) ≠ copies f z
  have localize (a : Fin t) (p : Fin t × I)
      (h : f (fun i => flip z {p} (a,i)) ≠ f (Y a)) : p ∈ T a := by
    rcases p with ⟨r,k⟩
    by_cases hr : a = r
    · subst r
      have row : (fun i => flip z {(a,k)} (a,i)) = flip (Y a) {k} := by
        funext i
        simp [flip,Y]
      rw [row] at h
      exact Finset.mem_image.mpr
        ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    · have row : (fun i => flip z {(r,k)} (a,i)) = Y a := by
        funext i
        simp [flip,Y,hr]
      exact False.elim (h (congrArg f row))
  change E.card ≤ max (t*u) v
  cases hz : copies f z with
  | false =>
    have zero (r : Fin t) : f (Y r) = false := by
      cases h : f (Y r) with
      | false => rfl
      | true =>
        have ht := (copies_true f z).mpr ⟨r,h⟩
        simp [hz] at ht
    have incl : E ⊆ Finset.univ.biUnion T := by
      intro p hp
      have ht : copies f (flip z {p}) = true := by
        simpa [hz] using (Finset.mem_filter.mp hp).2
      obtain ⟨r,hr⟩ := (copies_true f _).mp ht
      exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,
        localize r p (by rw [hr,zero r]; decide)⟩
    calc
      E.card ≤ (Finset.univ.biUnion T).card := Finset.card_le_card incl
      _ ≤ ∑ r : Fin t, (T r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin t, u := Finset.sum_le_sum fun r _ =>
        Finset.card_image_le.trans (lo (Y r) (zero r))
      _ = t*u := by simp
      _ ≤ _ := le_max_left _ _
  | true =>
    obtain ⟨r,hr⟩ := (copies_true f z).mp hz
    have incl : E ⊆ T r := by
      intro p hp
      apply localize
      intro he
      apply (Finset.mem_filter.mp hp).2
      rw [hz]
      exact (copies_true f _).mpr ⟨r,he.trans hr⟩
    exact (Finset.card_le_card incl).trans
      (Finset.card_image_le.trans ((hi (Y r) hr).trans (le_max_right _ _)))

theorem copies_packing {I : Type} [Fintype I] (t : ℕ)
    (f : (I → Bool) → Bool) {b d : ℕ} (A : Fin b → Finset I)
    (base : f (fun _ => false) = false)
    (hit : ∀ j, f (flip (fun _ => false) (A j)) = true)
    (load : ∀ i, Fintype.card {j : Fin b // i ∈ A j} ≤ d) :
    ∃ D : Fin (t*b) → Finset (Fin t × I),
      copies (t := t) f (fun _ => false) = false ∧
      (∀ j, copies f (flip (fun _ => false) (D j)) = true) ∧
      ∀ p, Fintype.card {j : Fin (t*b) // p ∈ D j} ≤ d := by
  classical
  let e : Fin t × Fin b ≃ Fin (t*b) := finProdFinEquiv
  let D (j : Fin (t*b)) := (A (e.symm j).2).image (Prod.mk (e.symm j).1)
  have memD (j : Fin (t*b)) (a : Fin t) (i : I) :
      (a,i) ∈ D j ↔ (e.symm j).1 = a ∧ i ∈ A (e.symm j).2 := by
    constructor
    · intro h
      obtain ⟨l,hl,he⟩ := Finset.mem_image.mp h
      exact ⟨congrArg Prod.fst he,(congrArg Prod.snd he : l = i) ▸ hl⟩
    · rintro ⟨ha,hi⟩
      exact Finset.mem_image.mpr ⟨i,hi,Prod.ext ha rfl⟩
  refine ⟨D,by simp [copies,base],?_,?_⟩
  · intro j
    apply (copies_true f _).mpr
    refine ⟨(e.symm j).1,?_⟩
    have row : (fun i => flip (fun _ => false) (D j) ((e.symm j).1,i)) =
        flip (fun _ => false) (A (e.symm j).2) := by
      funext i
      simp [flip,memD]
    rw [row]
    exact hit _
  · rintro ⟨a,i⟩
    let R : {j : Fin (t*b) // (a,i) ∈ D j} → {l : Fin b // i ∈ A l} :=
      fun j => ⟨(e.symm j.val).2,((memD j.val a i).mp j.property).2⟩
    refine (Fintype.card_le_of_injective R ?_).trans (load i)
    intro j l he
    apply Subtype.ext
    apply e.symm.injective
    exact Prod.ext ((((memD j.val a i).mp j.property).1).trans
      (((memD l.val a i).mp l.property).1.symm)) (congrArg Subtype.val he)

end FracOR
```

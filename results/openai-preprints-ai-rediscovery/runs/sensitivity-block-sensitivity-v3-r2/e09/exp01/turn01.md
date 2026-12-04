```lean
namespace Rect

noncomputable def bits {I : Type} (S : Finset I) : I → Bool :=
  fun i => decide (i ∈ S)

def Row {I : Type} (f : (I → Bool) → Bool) (B : Finset I) : Prop :=
  B.Nonempty ∧ ∀ S ⊆ B, f (bits S) = decide (S = B)

def comp {I J : Type} (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (x : I × J → Bool) : Bool :=
  f (fun i => g (fun j => x (i,j)))

theorem row_product {I J : Type} {f : (I → Bool) → Bool}
    {g : (J → Bool) → Bool} {B : Finset I} {D : Finset J}
    (hB : Row f B) (hD : Row g D) : Row (comp f g) (B ×ˢ D) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := hB.1
    obtain ⟨j, hj⟩ := hD.1
    exact ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩⟩
  intro S hS
  let R (i : I) := D.filter (fun j => (i,j) ∈ S)
  have hr (i : I) : R i ⊆ D := Finset.filter_subset _ _
  have hx (i : I) : (fun j => bits S (i,j)) = bits (R i) := by
    funext j
    by_cases h : (i,j) ∈ S
    · have h' := (Finset.mem_product.mp (hS h)).2
      simp [bits, R, h, h']
    · simp [bits, R, h]
  let T := B.filter fun i => R i = D
  have ht : T ⊆ B := Finset.filter_subset _ _
  have hv : (fun i => g (fun j => bits S (i,j))) = bits T := by
    funext i
    rw [hx, hD.2 (R i) (hr i)]
    by_cases hi : i ∈ B
    · simp [bits,T,hi]
    · have hn : R i ≠ D := by
        intro he
        obtain ⟨j,hj⟩ := hD.1
        have hj' : j ∈ R i := he.symm ▸ hj
        exact hi (Finset.mem_product.mp (hS (Finset.mem_filter.mp hj').2)).1
      simp [bits,T,hi,hn]
  have he : T = B ↔ S = B ×ˢ D := by
    constructor
    · intro h
      apply Finset.Subset.antisymm hS
      intro p hp
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
      have hi' : p.1 ∈ T := h.symm ▸ hi
      have hd : R p.1 = D := (Finset.mem_filter.mp hi').2
      have hj' : p.2 ∈ R p.1 := hd.symm ▸ hj
      exact (Finset.mem_filter.mp hj').2
    · rintro rfl
      apply Finset.Subset.antisymm ht
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨hi, Finset.Subset.antisymm (hr i) ?_⟩
      intro j hj
      exact Finset.mem_filter.mpr ⟨hj, Finset.mem_product.mpr ⟨hi,hj⟩⟩
  unfold comp
  rw [hv, hB.2 T ht]
  simp only [he]

noncomputable def dirs {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) := Finset.univ.filter fun i => f (flip x {i}) ≠ f x

theorem dirs_le {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    (dirs f x).card ≤ sensitivity f :=
  Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

theorem sensitivity_comp {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    sensitivity (comp f g) ≤ sensitivity f * sensitivity g := by
  classical
  apply Finset.sup_le
  intro x _
  let v (i : I) := fun j : J => x (i,j)
  let u (i : I) := g (v i)
  let A := dirs f u
  let E (i : I) := (dirs g (v i)).image (Prod.mk i)
  have hsub : dirs (comp f g) x ⊆ A.biUnion E := by
    rintro ⟨i,j⟩ hp
    have hc := (Finset.mem_filter.mp hp).2
    let w (k : I) := g (fun l : J => flip x {(i,j)} (k,l))
    have hw : w i = g (flip (v i) {j}) := by
      apply congrArg g
      funext l
      simp [flip,v]
    have haway (k : I) (hk : k ≠ i) : w k = u k := by
      apply congrArg g
      funext l
      simp [flip,v,hk]
    change f w ≠ f u at hc
    have hg : g (flip (v i) {j}) ≠ u i := by
      intro he
      apply hc
      apply congrArg f
      funext k
      by_cases hk : k = i
      · subst k
        exact hw.trans he
      · exact haway k hk
    have hw' : w = flip u {i} := by
      funext k
      by_cases hk : k = i
      · subst k
        simp only [flip, Finset.mem_singleton, if_pos rfl, hw]
        cases hu : u i <;> cases hv : g (flip (v i) {j}) <;> simp_all
      · simpa [flip,hk] using haway k hk
    have hi : i ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw' ▸ hc⟩
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩,rfl⟩⟩
  change (dirs (comp f g) x).card ≤ _
  calc
    _ ≤ (A.biUnion E).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ A, (E i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ A, sensitivity g := Finset.sum_le_sum fun i _ =>
      Finset.card_image_le.trans (dirs_le g (v i))
    _ = A.card * sensitivity g := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (dirs_le f u)

end Rect
```

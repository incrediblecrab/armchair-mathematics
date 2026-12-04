```lean
namespace WeightedAmp

noncomputable def compose {I J : Type} (g : (I → Bool) → Bool)
    (f : (J → Bool) → Bool) (x : I × J → Bool) : Bool :=
  g (fun i => f (fun j => x (i,j)))

noncomputable def dirs {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) : Finset I := by
  classical
  exact Finset.univ.filter fun i => f (flip x {i}) ≠ f x

theorem mem_dirs {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (i : I) : i ∈ dirs f x ↔ f (flip x {i}) ≠ f x := by
  classical
  simp [dirs]

theorem local_comp {I J : Type} [Fintype I] [Fintype J] (g : (I → Bool) → Bool)
    (f : (J → Bool) → Bool) (w : Bool → ℝ) (A L : ℝ) (hA : 0 ≤ A)
    (hg : ∀ y, ∑ i ∈ dirs g y, w (y i) ≤ L * w (g y))
    (hf : ∀ z, (sensitivityAt f z : ℝ) ≤ A * w (f z))
    (x : I × J → Bool) :
    (sensitivityAt (compose g f) x : ℝ) ≤ A * L * w (compose g f x) := by
  classical
  let row (i : I) := fun j : J => x (i,j)
  let y (i : I) := f (row i)
  let basket (i : I) := (dirs f (row i)).image (fun j => (i,j))
  have sub : dirs (compose g f) x ⊆ (dirs g y).biUnion basket := by
    rintro ⟨i,j⟩ h
    have e (k : I) : (fun t => flip x {(i,j)} (k,t)) =
        if k = i then flip (row k) {j} else row k := by
      funext t
      by_cases hk : k = i <;> simp [flip, row, hk]
    have sensitive := (mem_dirs _ _ _).mp h
    change g (fun k => f (fun t => flip x {(i,j)} (k,t))) ≠ g y at sensitive
    simp_rw [e] at sensitive
    have inner : f (flip (row i) {j}) ≠ y i := by
      intro hn
      apply sensitive
      congr 1
      funext k
      by_cases hk : k = i <;> simp [hk, hn, y]
    have toggled : f (flip (row i) {j}) = !(y i) := by
      cases h₁ : f (flip (row i) {j}) <;> cases h₂ : y i <;> simp_all
    have outer : i ∈ dirs g y := by
      rw [mem_dirs]
      convert sensitive using 2
      funext k
      by_cases hk : k = i <;> simp [flip, hk, toggled, y]
    apply Finset.mem_biUnion.mpr
    exact ⟨i,outer,Finset.mem_image.mpr ⟨j,(mem_dirs _ _ _).mpr inner,rfl⟩⟩
  have count : sensitivityAt (compose g f) x ≤ ∑ i ∈ dirs g y, sensitivityAt f (row i) := by
    change (dirs (compose g f) x).card ≤ _
    calc
      _ ≤ _ := Finset.card_le_card sub
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum (fun i _ => (Finset.card_image_le : (basket i).card ≤ _))
  calc
    _ ≤ ∑ i ∈ dirs g y, (sensitivityAt f (row i) : ℝ) := by exact_mod_cast count
    _ ≤ ∑ i ∈ dirs g y, A * w (y i) := Finset.sum_le_sum fun i _ => hf (row i)
    _ = A * ∑ i ∈ dirs g y, w (y i) := (Finset.mul_sum ..).symm
    _ ≤ A * (L * w (g y)) := mul_le_mul_of_nonneg_left (hg y) hA
    _ = _ := (mul_assoc ..).symm

end WeightedAmp
```

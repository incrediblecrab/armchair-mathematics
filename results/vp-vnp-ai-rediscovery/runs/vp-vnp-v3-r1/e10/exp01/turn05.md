```lean
namespace LBTri

structure Form (K B : Type) where
  input : B → K
  aux : ℕ → K

def val {K B A : Type} [Field K] [Fintype B] [CommRing A] [Algebra K A]
    (f : Form K B) (b : B → A) (z : ℕ → A) (m : ℕ) : A :=
  (∑ i, f.input i • b i) + ∑ j ∈ Finset.range m, f.aux j • z j

def layer {K B A : Type} [Field K] [Fintype B] [CommRing A] [Algebra K A]
    (b : B → A) (z : ℕ → A) (m : ℕ) : Submodule K A where
  carrier := {x | ∃ f : Form K B, val f b z m = x}
  zero_mem' := ⟨⟨fun _ => 0, fun _ => 0⟩, by simp [val]⟩
  add_mem' := by
    rintro x y ⟨f, rfl⟩ ⟨g, rfl⟩
    refine ⟨⟨fun i => f.input i + g.input i, fun j => f.aux j + g.aux j⟩, ?_⟩
    simp only [val, add_smul, Finset.sum_add_distrib]
    abel
  smul_mem' := by
    rintro a x ⟨f, rfl⟩
    refine ⟨⟨fun i => a * f.input i, fun j => a * f.aux j⟩, ?_⟩
    simp only [val, mul_smul, smul_add, Finset.smul_sum]

theorem input_mem {K B A : Type} [Field K] [Fintype B] [CommRing A] [Algebra K A]
    (b : B → A) (z : ℕ → A) (m : ℕ) (i : B) : b i ∈ layer (K := K) b z m := by
  classical
  refine ⟨⟨fun j => if j = i then 1 else 0, fun _ => 0⟩, ?_⟩
  simp [val, ite_smul]

theorem val_update {K B A : Type} [Field K] [Fintype B] [CommRing A] [Algebra K A]
    (f : Form K B) (b : B → A) (z : ℕ → A) {m t : ℕ} (ht : t ≤ m) (x : A) :
    val f b (Function.update z m x) t = val f b z t := by
  unfold val
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Nat.ne_of_lt ((Finset.mem_range.mp hj).trans_le ht))]

def Reach {K B A : Type} [Field K] [Fintype B] [CommRing A] [Algebra K A]
    (b : B → A) (m : ℕ) (W : Submodule K A) : Prop :=
  ∃ (z : ℕ → A) (L R : ℕ → Form K B),
    (∀ t < m, z t = val (L t) b z t * val (R t) b z t) ∧ W ≤ layer b z m

theorem start {K B A : Type} [Field K] [Fintype B] [CommRing A] [Algebra K A]
    (b : B → A) : Reach b 0 (layer (K := K) b (fun _ => 0) 0) := by
  let f : Form K B := ⟨fun _ => 0, fun _ => 0⟩
  exact ⟨fun _ => 0, fun _ => f, fun _ => f, by simp, le_rfl⟩

theorem product {K B A : Type} [Field K] [Fintype B] [CommRing A] [Algebra K A]
    {b : B → A} {m : ℕ} {W : Submodule K A} {x y : A}
    (hW : Reach b m W) (hx : x ∈ W) (hy : y ∈ W) :
    ∃ T, Reach b (m+1) T ∧ W ≤ T ∧ x*y ∈ T := by
  classical
  obtain ⟨z, L, R, he, hrep⟩ := hW
  obtain ⟨f, hf⟩ := hrep hx
  obtain ⟨g, hg⟩ := hrep hy
  let z' := Function.update z m (x*y)
  let T := layer (K := K) b z' (m+1)
  refine ⟨T, ⟨z', Function.update L m f, Function.update R m g, ?_, le_rfl⟩, ?_, ?_⟩
  · intro t ht
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | rfl
    · simpa only [z', Function.update_of_ne h.ne, val_update _ _ _ h.le] using he t h
    · simp [z', val_update _ _ _ le_rfl, hf, hg]
  · intro a ha
    obtain ⟨u, hu⟩ := hrep ha
    let u' : Form K B := ⟨u.input, Function.update u.aux m 0⟩
    refine ⟨u', ?_⟩
    calc
      val u' b z' (m+1) = val u' b z' m := by simp [val, Finset.sum_range_succ, u']
      _ = val u' b z m := val_update _ _ _ le_rfl _
      _ = val u b z m := by
        unfold val
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        simp [u', Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.mp hj))]
      _ = a := hu
  · refine ⟨⟨fun _ => 0, fun j => if j = m then 1 else 0⟩, ?_⟩
    simp [val, ite_smul, z']

theorem idle {K B A : Type} [Field K] [Fintype B] [CommRing A] [Algebra K A]
    {b : B → A} {m : ℕ} {W : Submodule K A} (hW : Reach b m W) : Reach b (m+1) W := by
  obtain ⟨T, ⟨z, L, R, hz, hT⟩, hWT, _⟩ := product hW W.zero_mem W.zero_mem
  exact ⟨z, L, R, hz, hWT.trans hT⟩

end LBTri
```

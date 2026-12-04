```lean
namespace Retained

abbrev Bits (r : ℕ) := Finset (Fin r)

def cell {r : ℕ} (S K t : Bits r) : Finset (Bits r) :=
  S.powerset.filter (fun x => x ∩ K = t)

def marginal {r : ℕ} {R : Type} [AddCommMonoid R]
    (S K t : Bits r) (f : Bits r → R) : R :=
  ∑ x ∈ cell S K t, f x

def keys {r : ℕ} (A B I J T u : Bits r) : Finset (Bits r × Bits r) :=
  (I.powerset ×ˢ J.powerset).filter fun k =>
    k.1 ∩ B = k.2 ∩ A ∧ (k.1 ∪ k.2) ∩ T = u

@[simp] theorem mem_cell {r : ℕ} {x S K t : Bits r} :
    x ∈ cell S K t ↔ x ⊆ S ∧ x ∩ K = t := by simp [cell]

@[simp] theorem mem_keys {r : ℕ} {a b A B I J T u : Bits r} :
    (a,b) ∈ keys A B I J T u ↔
      (a ⊆ I ∧ b ⊆ J) ∧ a ∩ B = b ∩ A ∧ (a ∪ b) ∩ T = u := by
  simp [keys]

structure Routes {r : ℕ} (A B I J T : Bits r) : Prop where
  left : I ⊆ A
  right : J ⊆ B
  overlapLeft : A ∩ B ⊆ I
  overlapRight : A ∩ B ⊆ J
  passLeft : T ∩ A ⊆ I
  passRight : T ∩ B ⊆ J

theorem split_key {r : ℕ} {A B I J T u x : Bits r}
    (h : Routes A B I J T) (hx : x ∈ cell (A ∪ B) T u) :
    (x ∩ I, x ∩ J) ∈ keys A B I J T u := by
  obtain ⟨hl, hr, hol, hor, htl, htr⟩ := h
  obtain ⟨hx, rfl⟩ := mem_cell.mp hx
  simp only [Finset.subset_iff, Finset.mem_inter, Finset.mem_union] at *
  apply mem_keys.mpr
  refine ⟨⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_, ?_⟩ <;>
    ext i <;> simp only [Finset.mem_inter, Finset.mem_union] <;> grind

theorem join_parts {r : ℕ} {A B I J T u a b x y : Bits r}
    (h : Routes A B I J T) (hk : (a,b) ∈ keys A B I J T u)
    (hx : x ∈ cell A I a) (hy : y ∈ cell B J b) :
    (x ∪ y) ∈ cell (A ∪ B) T u ∧
    (x ∪ y) ∩ A = x ∧ (x ∪ y) ∩ B = y ∧
    (x ∪ y) ∩ I = a ∧ (x ∪ y) ∩ J = b := by
  obtain ⟨hl, hr, hol, hor, htl, htr⟩ := h
  obtain ⟨⟨ha,hb⟩, hab, rfl⟩ := mem_keys.mp hk
  obtain ⟨hx, rfl⟩ := mem_cell.mp hx
  obtain ⟨hy, rfl⟩ := mem_cell.mp hy
  rw [Finset.ext_iff] at hab
  simp only [Finset.subset_iff, Finset.mem_inter, Finset.mem_union] at *
  refine ⟨mem_cell.mpr ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [Finset.mem_union]
    grind
  all_goals ext i <;> simp only [Finset.mem_inter, Finset.mem_union] <;> grind

theorem marginal_mul {r : ℕ} {R : Type} [Semiring R] {A B I J T : Bits r}
    (h : Routes A B I J T) (u : Bits r) (f g : Bits r → R) :
    marginal (A ∪ B) T u (fun x => f (x ∩ A) * g (x ∩ B)) =
      ∑ k ∈ keys A B I J T u, marginal A I k.1 f * marginal B J k.2 g := by
  classical
  have hm : ∀ x ∈ cell (A ∪ B) T u, (x ∩ I, x ∩ J) ∈ keys A B I J T u :=
    fun _ hx => split_key h hx
  unfold marginal
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun x => f (x ∩ A) * g (x ∩ B))]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hk
  calc
    _ = ∑ z ∈ cell A I a ×ˢ cell B J b, f z.1 * g z.2 := by
      apply Finset.sum_bij' (fun x _ => (x ∩ A, x ∩ B)) (fun z _ => z.1 ∪ z.2)
      · intro x hx
        have he : (x ∩ I, x ∩ J) = (a,b) := (Finset.mem_filter.mp hx).2
        obtain ⟨ha,hb⟩ := Prod.mk.inj he
        apply Finset.mem_product.mpr
        exact ⟨mem_cell.mpr ⟨Finset.inter_subset_right, by
                 rw [Finset.inter_assoc, Finset.inter_eq_right.mpr h.left, ha]⟩,
               mem_cell.mpr ⟨Finset.inter_subset_right, by
                 rw [Finset.inter_assoc, Finset.inter_eq_right.mpr h.right, hb]⟩⟩
      · rintro ⟨x,y⟩ hz
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
        obtain ⟨hc, _, _, ha, hb⟩ := join_parts h hk hx hy
        exact Finset.mem_filter.mpr ⟨hc, Prod.ext ha hb⟩
      · intro x hx
        have hs := (mem_cell.mp (Finset.mem_filter.mp hx).1).1
        ext i
        simp only [Finset.subset_iff, Finset.mem_union, Finset.mem_inter] at hs ⊢
        grind
      · rintro ⟨x,y⟩ hz
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
        obtain ⟨_, ha, hb, _, _⟩ := join_parts h hk hx hy
        exact Prod.ext ha hb
      · intro x hx
        rfl
    _ = _ := by
      rw [Finset.sum_product]
      simp only [Finset.sum_mul, Finset.mul_sum]

def finer {r : ℕ} (I T u : Bits r) : Finset (Bits r) :=
  I.powerset.filter fun k => k ∩ T = u

theorem restrict_twice {r : ℕ} {x S I T : Bits r} (hx : x ⊆ S) (h : T ∩ S ⊆ I) :
    (x ∩ I) ∩ T = x ∩ T := by
  ext i
  simp only [Finset.subset_iff, Finset.mem_inter] at *
  grind

theorem marginal_refine {r : ℕ} {R : Type} [AddCommMonoid R] {S T I : Bits r}
    (h : T ∩ S ⊆ I) (u : Bits r) (f : Bits r → R) :
    marginal S T u f = ∑ k ∈ finer I T u, marginal S I k f := by
  classical
  have hm : ∀ x ∈ cell S T u, x ∩ I ∈ finer I T u := by
    intro x hx
    obtain ⟨hs, ht⟩ := mem_cell.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      (restrict_twice hs h).trans ht⟩
  unfold marginal
  rw [← Finset.sum_fiberwise_of_maps_to hm f]
  apply Finset.sum_congr rfl
  intro k hk
  have he : (cell S T u).filter (fun x => x ∩ I = k) = cell S I k := by
    ext x
    simp only [Finset.mem_filter, mem_cell]
    constructor
    · exact fun ⟨⟨hs,_⟩,hi⟩ => ⟨hs,hi⟩
    · rintro ⟨hs,hi⟩
      exact ⟨⟨hs, by rw [← restrict_twice hs h, hi, (Finset.mem_filter.mp hk).2]⟩, hi⟩
  rw [he]

theorem marginal_sq {r : ℕ} {R : Type} [CommSemiring R] [CharP R 2]
    (S T u : Bits r) (f : Bits r → R) :
    marginal S T u (fun x => (f x)^2) = (marginal S T u f)^2 := by
  exact (map_sum (frobenius R 2) f (cell S T u)).symm

theorem extend_join {r : ℕ} {S A T u y z : Bits r} (hA : A ⊆ S)
    (huT : u ⊆ T) (huS : u ⊆ S) (hy : y ∈ cell A T (u ∩ A))
    (hz : z ⊆ S \ (A ∪ T)) :
    (y ∪ z ∪ (u \ A)) ∈ cell S T u ∧
    (y ∪ z ∪ (u \ A)) ∩ A = y ∧ (y ∪ z ∪ (u \ A)) \ (A ∪ T) = z := by
  obtain ⟨hyA, hyt⟩ := mem_cell.mp hy
  rw [Finset.ext_iff] at hyt
  simp only [Finset.subset_iff, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at *
  refine ⟨mem_cell.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    simp only [Finset.mem_union, Finset.mem_sdiff]
    grind
  all_goals
    ext i
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    grind

theorem marginal_extend {r : ℕ} {R : Type} [AddCommMonoid R]
    {S A T u : Bits r} (hA : A ⊆ S) (huT : u ⊆ T) (huS : u ⊆ S) (f : Bits r → R) :
    marginal S T u (fun x => f (x ∩ A)) =
      (2 ^ (S \ (A ∪ T)).card : ℕ) • marginal A T (u ∩ A) f := by
  classical
  calc
    _ = ∑ z ∈ cell A T (u ∩ A) ×ˢ (S \ (A ∪ T)).powerset, f z.1 := by
      unfold marginal
      apply Finset.sum_bij' (fun x _ => (x ∩ A, x \ (A ∪ T)))
        (fun z _ => z.1 ∪ z.2 ∪ (u \ A))
      · intro x hx
        obtain ⟨hxs, he⟩ := mem_cell.mp hx
        apply Finset.mem_product.mpr
        refine ⟨mem_cell.mpr ⟨Finset.inter_subset_right, ?_⟩, Finset.mem_powerset.mpr ?_⟩
        · rw [← he]
          ext i
          simp only [Finset.mem_inter]
          tauto
        · intro i hi
          exact Finset.mem_sdiff.mpr ⟨hxs (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩
      · rintro ⟨y,z⟩ hyz
        obtain ⟨hy,hz⟩ := Finset.mem_product.mp hyz
        exact (extend_join hA huT huS hy (Finset.mem_powerset.mp hz)).1
      · intro x hx
        obtain ⟨_, he⟩ := mem_cell.mp hx
        rw [← he]
        ext i
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      · rintro ⟨y,z⟩ hyz
        obtain ⟨hy,hz⟩ := Finset.mem_product.mp hyz
        obtain ⟨_, ha, hb⟩ := extend_join hA huT huS hy (Finset.mem_powerset.mp hz)
        exact Prod.ext ha hb
      · intro x hx
        rfl
    _ = _ := by
      rw [Finset.sum_product]
      simp [marginal, Finset.smul_sum]

end Retained
```

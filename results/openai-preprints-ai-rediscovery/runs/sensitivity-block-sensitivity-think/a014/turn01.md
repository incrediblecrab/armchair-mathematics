```lean
namespace EqualWidthTensor

open scoped Classical BigOperators

noncomputable section

def point {I : Type} (A : Finset I) : I → Bool :=
  fun i => decide (i ∈ A)

def Minimal {I : Type} (f : (I → Bool) → Bool) (B : Finset I) : Prop :=
  ∀ A ⊆ B, f (point A) = true ↔ A = B

def plug {I J : Type} (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    (I × J → Bool) → Bool :=
  fun z => f (fun i => g (fun j => z (i,j)))

private theorem plug_minimal {I J : Type} [Fintype J]
    {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
    {B : Finset I} {D : Finset J} (hg : g (fun _ => false) = false)
    (hb : Minimal f B) (hd : Minimal g D) :
    Minimal (plug f g) (B.product D) := by
  classical
  intro A hA
  let R (i : I) := Finset.univ.filter (fun j : J => (i,j) ∈ A)
  let T := B.filter (fun i => R i = D)
  have memR (i : I) (j : J) : j ∈ R i ↔ (i,j) ∈ A := by simp [R]
  have sub (i : I) : R i ⊆ D := by
    intro j hj
    exact (Finset.mem_product.mp (hA ((memR i j).mp hj))).2
  have decoded : (fun i => g (fun j => point A (i,j))) = point T := by
    funext i
    have row : (fun j => point A (i,j)) = point (R i) := by
      funext j
      simp [point, R]
    rw [row]
    by_cases hi : i ∈ B
    · by_cases e : R i = D
      · rw [(hd (R i) (sub i)).mpr e]
        simp [point, T, hi, e]
      · have off : g (point (R i)) = false := by
          cases h : g (point (R i)) with
          | false => rfl
          | true => exact (e ((hd _ (sub i)).mp h)).elim
        rw [off]
        simp [point, T, hi, e]
    · have emp : R i = ∅ := by
        by_contra ne
        obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr ne
        exact hi (Finset.mem_product.mp (hA ((memR i j).mp hj))).1
      have zero : point (∅ : Finset J) = (fun _ => false) := by
        funext j
        simp [point]
      rw [emp, zero, hg]
      simp [point, T, hi]
  change f (fun i => g (fun j => point A (i,j))) = true ↔ _
  rw [decoded, hb T (Finset.filter_subset _ _)]
  constructor
  · intro he
    apply Finset.Subset.antisymm hA
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    have ht : i ∈ T := he.symm ▸ hi
    have er : R i = D := (Finset.mem_filter.mp ht).2
    exact (memR i j).mp (er.symm ▸ hj)
  · intro he
    apply Finset.Subset.antisymm (Finset.filter_subset _ _)
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨hi, ?_⟩
    ext j
    rw [memR, he]
    simp [hi]

private theorem bool_toggle {a b : Bool} : a ≠ b → a = !b := by
  cases a <;> cases b <;> decide

private theorem plug_sensitivity {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    sensitivity (plug f g) ≤ sensitivity f * sensitivity g := by
  classical
  apply Finset.sup_le
  intro z _
  let r (i : I) (j : J) := z (i,j)
  let y (i : I) := g (r i)
  let U := Finset.univ.filter (fun i => f (flip y {i}) ≠ f y)
  let V (i : I) := Finset.univ.filter (fun j => g (flip (r i) {j}) ≠ g (r i))
  let spread (i : I) := (V i).image (fun j => (i,j))
  have sub : (Finset.univ.filter (fun p : I × J =>
      plug f g (flip z {p}) ≠ plug f g z)) ⊆ U.biUnion spread := by
    rintro ⟨i,j⟩ hij
    let y' (a : I) := g (fun b => flip z {(i,j)} (a,b))
    have hc : f y' ≠ f y := (Finset.mem_filter.mp hij).2
    have same (a : I) (ha : a ≠ i) : y' a = y a := by
      apply congrArg g
      funext b
      simp [flip, r, ha]
    have diag : y' i = g (flip (r i) {j}) := by
      apply congrArg g
      funext b
      simp [flip, r]
    have cross : y' i ≠ y i := by
      intro e
      apply hc
      apply congrArg f
      funext a
      by_cases ha : a = i
      · simpa only [ha] using e
      · exact same a ha
    have outer : y' = flip y {i} := by
      funext a
      by_cases ha : a = i
      · subst a
        simpa [flip] using bool_toggle cross
      · simpa [flip, ha] using same a ha
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa only [outer] using hc
    · apply Finset.mem_image.mpr
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simpa only [diag] using cross
  calc
    sensitivityAt (plug f g) z ≤ (U.biUnion spread).card := Finset.card_le_card sub
    _ ≤ ∑ i ∈ U, (spread i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ U, sensitivity g := by
      apply Finset.sum_le_sum
      intro i _
      calc
        (spread i).card ≤ (V i).card := by apply Finset.card_image_le
        _ ≤ sensitivity g :=
          Finset.le_sup (f := sensitivityAt g) (Finset.mem_univ (r i))
    _ = U.card * sensitivity g := by simp
    _ ≤ sensitivity f * sensitivity g :=
      Nat.mul_le_mul_right _ (show U.card ≤ sensitivity f from
        Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ y))

def Ax (I : Type) : ℕ → Type
  | 0 => Unit
  | k+1 => I × Ax I k

instance axFintype (I : Type) [Fintype I] (k : ℕ) : Fintype (Ax I k) := by
  induction k with
  | zero => exact (inferInstance : Fintype Unit)
  | succ k ih =>
    letI : Fintype (Ax I k) := ih
    exact (inferInstance : Fintype (I × Ax I k))

def power {I : Type} (f : (I → Bool) → Bool) :
    (k : ℕ) → (Ax I k → Bool) → Bool
  | 0 => fun z => z ()
  | k+1 => plug f (power f k)

def box {I K : Type} (B : K → Finset I) :
    (k : ℕ) → (Fin k → K) → Finset (Ax I k)
  | 0, _ => {()}
  | k+1, w => (B (w 0)).product (box B k (fun t => w t.succ))

private theorem all_words {I K : Type} [Fintype I]
    (f : (I → Bool) → Bool) (hf : f (fun _ => false) = false)
    (B : K → Finset I) (hb : ∀ a, Minimal f (B a))
    (hd : Pairwise fun a b => Disjoint (B a) (B b)) (k : ℕ) :
    power f k (fun _ => false) = false ∧
    sensitivity (power f k) ≤ sensitivity f ^ k ∧
    (∀ w, Minimal (power f k) (box B k w) ∧
      (box B k w).card = ∏ t : Fin k, (B (w t)).card) ∧
    Pairwise (fun u v => Disjoint (box B k u) (box B k v)) := by
  classical
  induction k with
  | zero =>
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [pow_zero]
      apply Finset.sup_le
      intro x _
      calc
        sensitivityAt (power f 0) x ≤ (Finset.univ : Finset (Ax I 0)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = 1 := by change (Finset.univ : Finset Unit).card = 1; simp
    · intro w
      constructor
      · intro A hA
        change decide (() ∈ A) = true ↔ A = {()}
        rw [decide_eq_true_eq]
        constructor
        · intro h
          exact Finset.Subset.antisymm hA (Finset.singleton_subset_iff.mpr h)
        · rintro rfl
          exact Finset.mem_singleton_self _
      · simp [box]
    · intro u v huv
      exact (huv (Subsingleton.elim u v)).elim
  | succ k ih =>
    obtain ⟨h0,hS,hB,hD⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · change f (fun _ : I => power f k (fun _ => false)) = false
      simpa only [h0] using hf
    · calc
        sensitivity (power f (k+1)) ≤ sensitivity f * sensitivity (power f k) :=
          plug_sensitivity f (power f k)
        _ ≤ sensitivity f * sensitivity f ^ k := Nat.mul_le_mul_left _ hS
        _ = _ := by rw [pow_succ, Nat.mul_comm]
    · intro w
      let tail : Fin k → K := fun t => w t.succ
      refine ⟨plug_minimal h0 (hb (w 0)) (hB tail).1, ?_⟩
      change ((B (w 0)).product (box B k tail)).card = _
      rw [Finset.card_product, (hB tail).2, Fin.prod_univ_succ]
    · intro u v huv
      apply Finset.disjoint_left.mpr
      rintro ⟨i,j⟩ hu hv
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hu
      obtain ⟨hi',hj'⟩ := Finset.mem_product.mp hv
      have e : u 0 = v 0 := by
        by_contra ne
        exact Finset.disjoint_left.mp (hd ne) hi hi'
      have et : (fun t : Fin k => u t.succ) = (fun t : Fin k => v t.succ) := by
        by_contra ne
        exact Finset.disjoint_left.mp (hD ne) hj hj'
      exact huv (funext fun t => Fin.cases e (fun j => congrFun et j) t)

/-- A tensor power of an arbitrary minimal packing contains a packing of a single
minimal width. The loss is only polynomial in the tensor depth, even when the
original packing has no two blocks of the same width. -/
theorem equal_width_layer {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (hf : f (fun _ => false) = false)
    (B : K → Finset I) (hb : ∀ a, Minimal f (B a))
    (hd : Pairwise fun a b => Disjoint (B a) (B b)) (k : ℕ) :
    ∃ (W : Finset (Fin k → K)) (d : ℕ),
      power f k (fun _ => false) = false ∧
      sensitivity (power f k) ≤ sensitivity f ^ k ∧
      Fintype.card K ^ k ≤ (k+1) ^ Fintype.card K * W.card ∧
      (∀ w ∈ W, Minimal (power f k) (box B k w) ∧ (box B k w).card = d) ∧
      Pairwise (fun u v => Disjoint (box B k u) (box B k v)) := by
  classical
  obtain ⟨h0,hs,hb',hd'⟩ := all_words f hf B hb hd k
  let hist (w : Fin k → K) (a : K) : Fin (k+1) :=
    ⟨(Finset.univ.filter (fun t => w t = a)).card, Nat.lt_succ_of_le (by
      simpa using Finset.card_le_card
        (Finset.filter_subset (fun t : Fin k => w t = a) Finset.univ))⟩
  let fiber (c : K → Fin (k+1)) :=
    Finset.univ.filter (fun w : Fin k → K => hist w = c)
  obtain ⟨c, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (K → Fin (k+1))) (fun b => (fiber b).card)
    Finset.univ_nonempty
  refine ⟨fiber c, ∏ a : K, (B a).card ^ (c a).val, h0, hs, ?_, ?_, hd'⟩
  · have cover : (Finset.univ : Finset (Fin k → K)) ⊆ Finset.univ.biUnion fiber := by
      intro w _
      exact Finset.mem_biUnion.mpr ⟨hist w, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    calc
      Fintype.card K ^ k = (Finset.univ : Finset (Fin k → K)).card := by
        simp [Fintype.card_fun]
      _ ≤ (Finset.univ.biUnion fiber).card := Finset.card_le_card cover
      _ ≤ ∑ b : K → Fin (k+1), (fiber b).card := by apply Finset.card_biUnion_le
      _ ≤ ∑ _b : K → Fin (k+1), (fiber c).card :=
        Finset.sum_le_sum fun b h => hmax b h
      _ = _ := by simp [Fintype.card_fun]
  · intro w hw
    have ew : hist w = c := (Finset.mem_filter.mp hw).2
    refine ⟨(hb' w).1, ?_⟩
    rw [(hb' w).2, ← ew]
    calc
      (∏ t : Fin k, (B (w t)).card) =
          ∏ t : Fin k, ∏ a : K, (if w t = a then (B a).card else 1) := by simp
      _ = ∏ a : K, ∏ t : Fin k, (if w t = a then (B a).card else 1) :=
        Finset.prod_comm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro a _
        simp [hist, ← Finset.prod_filter]

end

end EqualWidthTensor
```

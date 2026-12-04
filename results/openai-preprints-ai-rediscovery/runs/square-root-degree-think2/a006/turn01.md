```lean
namespace ThreeHeavyLift

-- The light inputs are in {0,1} coordinates.  An affine row is a mixed
-- second difference in two heavy inputs; its slopes are integers.
def lin {ι : Type*} [Fintype ι] (u : ι → ℤ) (x : Cube ι) : ℤ :=
  ∑ i, if x i then u i else 0

abbrev row {ι : Type*} [Fintype ι] (a : ℤ) (u : ι → ℤ) (x : Cube ι) :=
  a + lin u x

abbrev band (p q : ℤ) : Prop :=
  (-2 ≤ p + q ∧ p + q ≤ 2) ∧ (-2 ≤ p - q ∧ p - q ≤ 2)

abbrev compatible (p q r : ℤ) : Prop := band p q ∧ band p r ∧ band q r

def digit (m : Fin 16) (k : ℕ) : ℤ := if m.val.testBit k then 1 else 0

-- m stores the output bits at 000, 001, 010, 100.  The three pair
-- differences and the vanishing heavy triple determine the other corners.
def corner (p q r : ℤ) (m : Fin 16) (j : Fin 8) : ℤ :=
  let s := digit m 0
  let a := digit m 1
  let b := digit m 2
  let c := digit m 3
  match j.val with
  | 0 => s
  | 1 => a
  | 2 => b
  | 3 => p + a + b - s
  | 4 => c
  | 5 => q + a + c - s
  | 6 => r + b + c - s
  | _ => p + q + r + a + b + c - 2*s

abbrev valid (p q r : ℤ) (m : Fin 16) : Prop :=
  ∀ j : Fin 8, 0 ≤ corner p q r m j ∧ corner p q r m j ≤ 1

def completion (p q r : ℤ) : Option (Fin 16) :=
  (List.finRange 16).find? (fun m => decide (valid p q r m))

private theorem necessary {p q r : ℤ} {m : Fin 16} (h : valid p q r m) :
    compatible p q r := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  dsimp only [corner] at h0 h1 h2 h3 h4 h5 h6 h7
  change band p q ∧ band p r ∧ band q r
  unfold band
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem grid : ∀ i j k : Fin 5,
    let p := (i.val : ℤ) - 2
    let q := (j.val : ℤ) - 2
    let r := (k.val : ℤ) - 2
    compatible p q r → ∃ m : Fin 16, completion p q r = some m ∧ valid p q r m := by
  decide +kernel

private theorem sufficient {p q r : ℤ} (h : compatible p q r) :
    ∃ m : Fin 16, completion p q r = some m ∧ valid p q r m := by
  have bounds {a b : ℤ} (hb : band a b) :
      (-2 ≤ a ∧ a ≤ 2) ∧ (-2 ≤ b ∧ b ≤ 2) := by
    obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := hb
    omega
  have idx (a : ℤ) (ha : -2 ≤ a ∧ a ≤ 2) :
      ∃ i : Fin 5, (i.val : ℤ) - 2 = a := by
    refine ⟨⟨(a+2).toNat, by omega⟩, ?_⟩
    change ((a+2).toNat : ℤ) - 2 = a
    omega
  obtain ⟨i, hi⟩ := idx p (bounds h.1).1
  obtain ⟨j, hj⟩ := idx q (bounds h.1).2
  obtain ⟨k, hk⟩ := idx r (bounds h.2.1).2
  simpa only [hi, hj, hk] using
    (grid i j k (by simpa only [hi, hj, hk] using h))

private theorem width {ι : Type*} [Fintype ι] (a : ℤ) (u : ι → ℤ)
    (h : ∀ x : Cube ι, -2 ≤ row a u x ∧ row a u x ≤ 2) :
    (∑ i, |u i|) ≤ 4 := by
  classical
  let x : Cube ι := fun i => decide (0 ≤ u i)
  let y : Cube ι := fun i => decide (u i < 0)
  have diff : lin u x - lin u y = ∑ i, |u i| := by
    unfold lin
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hp : 0 ≤ u i
    · simp [x, y, hp, not_lt.mpr hp, abs_of_nonneg hp]
    · have hn := lt_of_not_ge hp
      simp [x, y, hp, hn, abs_of_neg hn]
  have hx := (h x).2
  have hy := (h y).1
  change a + lin u x ≤ 2 at hx
  change -2 ≤ a + lin u y at hy
  omega

private def cost (p q : ℤ) : ℤ := |p+q| + |p-q|

private theorem pair_cost {ι : Type*} [Fintype ι] (a b : ℤ) (u v : ι → ℤ)
    (h : ∀ x, band (row a u x) (row b v x)) :
    (∑ i, cost (u i) (v i)) ≤ 8 := by
  have add (x : Cube ι) : lin (fun i => u i + v i) x = lin u x + lin v x := by
    unfold lin
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases hx : x i <;> simp [hx]
  have sub (x : Cube ι) : lin (fun i => u i - v i) x = lin u x - lin v x := by
    unfold lin
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases hx : x i <;> simp [hx]
  have hp := width (a+b) (fun i => u i + v i) (by
    intro x
    obtain ⟨lo, hi⟩ := (h x).1
    dsimp only [row] at lo hi ⊢
    rw [add]
    omega)
  have hm := width (a-b) (fun i => u i - v i) (by
    intro x
    obtain ⟨lo, hi⟩ := (h x).2
    dsimp only [row] at lo hi ⊢
    rw [sub]
    omega)
  unfold cost
  rw [Finset.sum_add_distrib]
  omega

private theorem charge (p q r : ℤ) (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    4 ≤ cost p q + cost p r + cost q r := by
  have aux (a b : ℤ) :
      2*a ≤ cost a b ∧ -(2*a) ≤ cost a b ∧
      2*b ≤ cost a b ∧ -(2*b) ≤ cost a b := by
    have := le_abs_self (a+b)
    have := neg_le_abs (a+b)
    have := le_abs_self (a-b)
    have := neg_le_abs (a-b)
    unfold cost
    omega
  have := aux p q
  have := aux p r
  have := aux q r
  omega

-- Exact projection for a three-heavy search.  The pair rows can be lifted
-- precisely under these band tests, and together use at most six light
-- inputs.  The lower-heavy rows of a lift still need their light-degree tests.
theorem affine_pair_lift {ι : Type*} [Fintype ι] (a b c : ℤ) (u v w : ι → ℤ) :
    (∀ x, compatible (row a u x) (row b v x) (row c w x)) ↔
      (Finset.univ.filter (fun i => u i ≠ 0 ∨ v i ≠ 0 ∨ w i ≠ 0)).card ≤ 6 ∧
      ∃ m : Cube ι → Fin 16, ∀ x,
        completion (row a u x) (row b v x) (row c w x) = some (m x) ∧
        valid (row a u x) (row b v x) (row c w x) (m x) := by
  classical
  constructor
  · intro h
    choose m hm using fun x => sufficient (h x)
    refine ⟨?_, m, hm⟩
    let s := Finset.univ.filter (fun i => u i ≠ 0 ∨ v i ≠ 0 ∨ w i ≠ 0)
    have huv := pair_cost a b u v (fun x => (h x).1)
    have huw := pair_cost a c u w (fun x => (h x).2.1)
    have hvw := pair_cost b c v w (fun x => (h x).2.2)
    let z (i : ι) := cost (u i) (v i) + cost (u i) (w i) + cost (v i) (w i)
    have hz (i : ι) : 0 ≤ z i := by dsimp [z, cost]; positivity
    have cap : (s.card : ℤ) * 4 ≤ 24 := calc
      _ = ∑ _i ∈ s, (4 : ℤ) := by simp
      _ ≤ ∑ i ∈ s, z i := Finset.sum_le_sum fun i hi =>
        charge _ _ _ (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i, z i := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ s) (fun i _ _ => hz i)
      _ ≤ 24 := by
        dsimp only [z]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        omega
    change s.card ≤ 6
    omega
  · rintro ⟨_, m, hm⟩ x
    exact necessary (hm x).2

end ThreeHeavyLift
```

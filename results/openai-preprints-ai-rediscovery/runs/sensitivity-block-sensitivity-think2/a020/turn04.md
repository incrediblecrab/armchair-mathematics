```lean
namespace IsolatedPort

noncomputable section

def axesAt {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

private theorem undo {I : Type} (x : I → Bool) (i : I) :
    flip (flip x {i}) {i} = x := by
  classical
  funext j
  by_cases h : j = i <;> simp [flip, h]

private theorem opposite {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

/-- Charging an edge from its other endpoint removes the colour weights,
at the price of squaring each coordinate price and the budget. -/
theorem square_budget {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (p : I → ℕ) (w : Bool → ℕ) (L : ℕ) (hw : ∀ b, 0 < w b)
    (budget : ∀ z, (∑ i ∈ axesAt f z, p i * w (z i)) ≤ L * w (f z))
    (x : I → Bool) : (∑ i ∈ axesAt f x, p i ^ 2) ≤ L ^ 2 := by
  classical
  have edge (z : I → Bool) {i : I} (hi : i ∈ axesAt f z) :
      p i * w (z i) ≤ L * w (f z) :=
    (Finset.single_le_sum (f := fun j => p j * w (z j))
      (fun _ _ => Nat.zero_le _) hi).trans (budget z)
  have dual (i : I) (hi : i ∈ axesAt f x) : p i * w (f x) ≤ L * w (x i) := by
    by_cases h : x i = f x
    · simpa only [h] using edge x hi
    let y := flip x {i}
    have hf : f y ≠ f x := (Finset.mem_filter.mp hi).2
    have back : flip y {i} = x := undo x i
    have rev : f (flip y {i}) ≠ f y := by rw [back]; exact hf.symm
    have hm : i ∈ axesAt f y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rev⟩
    have hv : y i = !(x i) := by simp [y, flip]
    have bit : y i = f x := hv.trans (opposite h)
    have out : f y = x i := (opposite hf.symm).symm.trans (opposite h.symm)
    simpa only [bit, out] using edge y hm
  have scaled : (∑ i ∈ axesAt f x, p i ^ 2) * w (f x) ≤ L ^ 2 * w (f x) := calc
    _ = ∑ i ∈ axesAt f x, p i * (p i * w (f x)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i ∈ axesAt f x, p i * (L * w (x i)) :=
      Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (dual i hi)
    _ = L * (∑ i ∈ axesAt f x, p i * w (x i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ L * (L * w (f x)) := Nat.mul_le_mul_left L (budget x)
    _ = _ := by ring
  by_contra! h
  exact (not_lt_of_ge scaled) (Nat.mul_lt_mul_of_pos_right h (hw _))

def Agrees {I : Type} (A : Finset I) (z x : I → Bool) : Prop :=
  ∀ i ∈ A, z i = x i

/-- The subcube fixing `A` to its values in `x` is an entire accepting
component. No condition is imposed at distance two or more from it. -/
structure Cell {I : Type} (f : (I → Bool) → Bool) (A : Finset I)
    (x : I → Bool) : Prop where
  inside : ∀ z, Agrees A z x → f z = true
  outside : ∀ z, Agrees A z x → ∀ i ∈ A, f (flip z {i}) = false

def exposed {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x y : I → Bool) :
    Finset I :=
  (axesAt f x).filter fun i => y i = true

private theorem fixed_edge {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    {A : Finset I} {x : I → Bool} (c : Cell f A x) {i : I} (hi : i ∈ A) :
    i ∈ axesAt f x := by
  have agree : Agrees A x x := fun _ _ => rfl
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, by simp [c.outside x agree i hi, c.inside x agree]⟩

private theorem mutual_exposure {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    (zero : f (fun _ => false) = false) {A B : Finset I} {x y : I → Bool}
    (ca : Cell f A x) (cb : Cell f B y) :
    2 ≤ (exposed f x y).card + (exposed f y x).card := by
  classical
  let z : I → Bool := fun i => if i ∈ B then y i else x i
  have gb : Agrees B z y := by intro i hi; simp [z, hi]
  have good : f z = true := cb.inside z gb
  let D := A.filter fun i => z i ≠ x i
  have memD {i : I} : i ∈ D ↔ i ∈ A ∧ z i ≠ x i := by simp [D]
  by_cases empty : D = ∅
  · have ga : Agrees A z x := by
      intro i hi
      by_contra h
      have hn : i ∉ D := by simp [empty]
      exact hn (memD.mpr ⟨hi, h⟩)
    have positive : ∃ i ∈ A, x i = true := by
      by_contra none
      have az : Agrees A (fun _ => false) x := by
        intro i hi
        cases e : x i with
        | false => rfl
        | true => exact (none ⟨i, hi, e⟩).elim
      exact (by decide : (false : Bool) ≠ true) (zero.symm.trans (ca.inside _ az))
    obtain ⟨i, ia, hx⟩ := positive
    have ib : i ∈ B := by
      by_contra hn
      have alt : Agrees B (flip z {i}) y := by
        intro j hj
        have ne : j ≠ i := fun e => hn (e ▸ hj)
        simpa [flip, ne] using gb j hj
      exact (by decide : (false : Bool) ≠ true)
        ((ca.outside z ga i ia).symm.trans (cb.inside _ alt))
    have hy : y i = true := (gb i ib).symm.trans ((ga i ia).trans hx)
    have e₁ : i ∈ exposed f x y := Finset.mem_filter.mpr ⟨fixed_edge ca ia, hy⟩
    have e₂ : i ∈ exposed f y x := Finset.mem_filter.mpr ⟨fixed_edge cb ib, hx⟩
    have p₁ : 0 < (exposed f x y).card := Finset.card_pos.mpr ⟨i, e₁⟩
    have p₂ : 0 < (exposed f y x).card := Finset.card_pos.mpr ⟨i, e₂⟩
    omega
  · have notOne : D.card ≠ 1 := by
      intro one
      obtain ⟨i, single⟩ := Finset.card_eq_one.mp one
      have hi : i ∈ D := by simp [single]
      have ga : Agrees A (flip z {i}) x := by
        intro j hj
        by_cases eq : j = i
        · subst j
          simpa [flip] using opposite (memD.mp hi).2
        · have hn : j ∉ D := by simp [single, eq]
          have same : z j = x j := by
            by_contra h
            exact hn (memD.mpr ⟨hj, h⟩)
          simpa [flip, eq] using same
      have bad : f z = false := by
        simpa only [undo] using ca.outside _ ga i (memD.mp hi).1
      exact (by decide : (true : Bool) ≠ false) (good.symm.trans bad)
    have pos : 0 < D.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    have two : 2 ≤ D.card := by omega
    have incl : D ⊆ exposed f x y ∪ exposed f y x := by
      intro i hi
      have ia := (memD.mp hi).1
      have ib : i ∈ B := by
        by_contra hn
        exact (memD.mp hi).2 (by simp [z, hn])
      have ne : y i ≠ x i := fun e => (memD.mp hi).2 ((gb i ib).trans e)
      cases ey : y i with
      | true =>
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨fixed_edge ca ia, ey⟩))
      | false =>
        have ex : x i = true := by simpa [ey] using (opposite ne).symm
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨fixed_edge cb ib, ex⟩))
    exact two.trans ((Finset.card_le_card incl).trans (Finset.card_union_le _ _))

private theorem count_filter {I : Type} (S : Finset I) (R : I → Prop) [DecidablePred R] :
    (S.filter R).card = ∑ i ∈ S, if R i then (1 : ℕ) else 0 := by
  calc
    _ = ∑ _i ∈ S.filter R, (1 : ℕ) := by simp
    _ = _ := by rw [Finset.sum_filter]

/-- An isolated-subcube construction cannot give a strict joint port/colour
seed, even with repeated keys, unequal prices, and extra unkeyed components. -/
theorem isolated_cells_no_seed {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (word : K → I → Bool) (fixed : K → Finset I)
    (p : I → ℕ) (w : Bool → ℕ) (L : ℕ)
    (zero : f (fun _ => false) = false) (cells : ∀ a, Cell f (fixed a) (word a))
    (load : ∀ i, (Finset.univ.filter fun a => word a i = true).card ≤ p i ^ 2)
    (hw : ∀ b, 0 < w b)
    (budget : ∀ z, (∑ i ∈ axesAt f z, p i * w (z i)) ≤ L * w (f z)) :
    Fintype.card K ≤ L ^ 2 := by
  classical
  let E (a b : K) := (exposed f (word a) (word b)).card
  have pair (a b : K) : 2 ≤ E a b + E b a :=
    mutual_exposure zero (cells a) (cells b)
  have row (a : K) : (∑ b : K, E a b) ≤ L ^ 2 := by
    let S := axesAt f (word a)
    calc
      _ = ∑ b : K, ∑ i ∈ S, if word b i = true then (1 : ℕ) else 0 :=
        Finset.sum_congr rfl fun b _ => count_filter S (fun i => word b i = true)
      _ = ∑ i ∈ S, ∑ b : K, if word b i = true then (1 : ℕ) else 0 := Finset.sum_comm
      _ ≤ ∑ i ∈ S, p i ^ 2 := Finset.sum_le_sum fun i _ =>
        (count_filter (Finset.univ : Finset K) (fun b => word b i = true)).symm.trans (load i)
      _ ≤ L ^ 2 := square_budget f p w L hw budget (word a)
  have total : (∑ a : K, ∑ b : K, E a b) ≤ Fintype.card K * L ^ 2 := calc
    _ ≤ ∑ _a : K, L ^ 2 := Finset.sum_le_sum fun a _ => row a
    _ = _ := by simp
  have twice : Fintype.card K * Fintype.card K * 2 ≤
      (∑ a : K, ∑ b : K, E a b) + (∑ a : K, ∑ b : K, E a b) := calc
    _ = ∑ _a : K, ∑ _b : K, (2 : ℕ) := by simp [mul_assoc]
    _ ≤ ∑ a : K, ∑ b : K, (E a b + E b a) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => pair a b
    _ = (∑ a : K, ∑ b : K, E a b) + (∑ a : K, ∑ b : K, E b a) := by
      simp only [Finset.sum_add_distrib]
    _ = _ := by
      have sw : (∑ a : K, ∑ b : K, E b a) = ∑ b : K, ∑ a : K, E b a :=
        Finset.sum_comm
      exact congrArg (fun t : ℕ => (∑ a : K, ∑ b : K, E a b) + t) sw
  by_contra! h
  have hp : 0 < Fintype.card K := lt_of_le_of_lt (Nat.zero_le _) h
  have lt := Nat.mul_lt_mul_of_pos_left h hp
  omega

end
end IsolatedPort
```

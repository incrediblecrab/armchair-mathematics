```lean
namespace BallSeed

def parents {I : Type} [DecidableEq I] (g : Finset I → Bool)
    (X : Finset I) (v : Bool) : Finset I :=
  X.filter fun i => g (X.erase i) = v

def deletionOK {I : Type} [DecidableEq I] (a b : ℕ)
    (g : Finset I → Bool) (X : Finset I) : Prop :=
  (parents g X (!(g X))).card ≤ if g X then b else a

private theorem split_count {I : Type} [DecidableEq I]
    (S : Finset I) (p : I → Bool) :
    (S.filter fun i => p i = false).card +
      (S.filter fun i => p i = true).card = S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    cases h : p i <;> simp [Finset.filter_insert, h, hi] <;> omega

set_option maxHeartbeats 1500000 in
private theorem parent_gap {I : Type} [DecidableEq I]
    (a b : ℕ) (g : Finset I → Bool) (X : Finset I)
    (big : a + b + a*b + 1 < X.card)
    (ok : ∀ i ∈ X, deletionOK a b g (X.erase i)) :
    (parents g X true).card ≤ a ∨ (parents g X false).card ≤ b := by
  classical
  let Y := parents g X true
  let N := parents g X false
  let e (i j : I) := g ((X.erase i).erase j)
  have ymem {i : I} (hi : i ∈ Y) : i ∈ X ∧ g (X.erase i) = true :=
    Finset.mem_filter.mp hi
  have nmem {j : I} (hj : j ∈ N) : j ∈ X ∧ g (X.erase j) = false :=
    Finset.mem_filter.mp hj
  have distinct {i j : I} (hi : i ∈ Y) (hj : j ∈ N) : i ≠ j := by
    rintro rfl
    have h := (nmem hj).2
    simp [(ymem hi).2] at h
  have row (i : I) (hi : i ∈ Y) :
      (N.filter fun j => e i j = false).card ≤ b := by
    have sub : (N.filter fun j => e i j = false) ⊆ parents g (X.erase i) false := by
      intro j hj
      obtain ⟨hn, he⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨(distinct hi hn).symm, (nmem hn).1⟩, he⟩
    exact (Finset.card_le_card sub).trans
      (by simpa [deletionOK, (ymem hi).2] using ok i (ymem hi).1)
  have col (j : I) (hj : j ∈ N) :
      (Y.filter fun i => e i j = true).card ≤ a := by
    have sub : (Y.filter fun i => e i j = true) ⊆ parents g (X.erase j) true := by
      intro i hi
      obtain ⟨hy, he⟩ := Finset.mem_filter.mp hi
      have swap : (X.erase i).erase j = (X.erase j).erase i := by
        ext t
        simp [and_left_comm, and_comm, and_assoc]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨distinct hy hj, (ymem hy).1⟩,
          by simpa only [e, swap] using he⟩
    exact (Finset.card_le_card sub).trans
      (by simpa [deletionOK, (nmem hj).2] using ok j (nmem hj).1)
  have cross : Y.card * N.card ≤ Y.card * b + N.card * a := by
    calc
      Y.card * N.card = ∑ i ∈ Y,
          ((N.filter fun j => e i j = false).card +
           (N.filter fun j => e i j = true).card) := by
             simp [split_count, nsmul_eq_mul]
      _ = (∑ i ∈ Y, (N.filter fun j => e i j = false).card) +
          (∑ i ∈ Y, (N.filter fun j => e i j = true).card) :=
            Finset.sum_add_distrib
      _ = (∑ i ∈ Y, (N.filter fun j => e i j = false).card) +
          (∑ j ∈ N, (Y.filter fun i => e i j = true).card) := by
            congr 1
            simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
            exact Finset.sum_comm
      _ ≤ (∑ _i ∈ Y, b) + (∑ _j ∈ N, a) :=
            Nat.add_le_add (Finset.sum_le_sum row) (Finset.sum_le_sum col)
      _ = _ := by simp [nsmul_eq_mul]
  have size : N.card + Y.card = X.card :=
    split_count X (fun i => g (X.erase i))
  change Y.card ≤ a ∨ N.card ≤ b
  by_contra! h
  obtain ⟨u, hu⟩ : ∃ u, Y.card = a + 1 + u :=
    ⟨Y.card - (a+1), by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, N.card = b + 1 + v :=
    ⟨N.card - (b+1), by omega⟩
  rw [hu, hv] at cross size
  nlinarith only [cross, size, big, Nat.zero_le (u*v)]

def fill {I : Type} [DecidableEq I] (a R : ℕ)
    (seed : Finset I → Bool) (k : ℕ) : Finset I → Bool :=
  Nat.rec seed (fun t g X =>
    if X.card ≤ R+t then g X else decide (a < (parents g X true).card)) k

/-- At the weighted search target `(L,q) = (3,3/2)`, take `a = 2`, `b = 3`:
a radius-12 seed respecting the deletion budgets always completes explicitly,
in any dimension, without a deletion-budget failure. This does not yet
certify the mixed addition/deletion stars of the completed table. -/
theorem deletion_seed_completion {I : Type} [Fintype I] [DecidableEq I]
    (a b R : ℕ) (seed : Finset I → Bool)
    (hR : a + b + a*b + 1 ≤ R)
    (hs : ∀ X, X.card ≤ R → deletionOK a b seed X) :
    (∀ X, X.card ≤ R → fill a R seed (Fintype.card I) X = seed X) ∧
    ∀ X, deletionOK a b (fill a R seed (Fintype.card I)) X := by
  have stages (k : ℕ) :
      (∀ X, X.card ≤ R → fill a R seed k X = seed X) ∧
      ∀ X, X.card ≤ R+k → deletionOK a b (fill a R seed k) X := by
    induction k with
    | zero => exact ⟨fun _ _ => rfl, hs⟩
    | succ k ih =>
      let g := fill a R seed k
      let g' := fill a R seed (k+1)
      have rule (X : Finset I) : g' X =
          if X.card ≤ R+k then g X else decide (a < (parents g X true).card) := rfl
      have old (X : Finset I) (hx : X.card ≤ R+k) : g' X = g X := by
        rw [rule, if_pos hx]
      refine ⟨fun X hx => (old X (by omega)).trans (ih.1 X hx), ?_⟩
      intro X hx
      change deletionOK a b g' X
      have small (i : I) (hi : i ∈ X) : (X.erase i).card ≤ R+k := by
        rw [Finset.card_erase_of_mem hi]
        omega
      have same (v : Bool) : parents g' X v = parents g X v := by
        unfold parents
        apply Finset.filter_congr
        intro i hi
        rw [old _ (small i hi)]
      unfold deletionOK
      rw [same]
      by_cases ho : X.card ≤ R+k
      · rw [old X ho]
        exact ih.2 X ho
      · have gap := parent_gap a b g X (by omega)
            (fun i hi => ih.2 _ (small i hi))
        rw [rule, if_neg ho]
        by_cases ha : (parents g X true).card ≤ a
        · simpa [Nat.not_lt_of_ge ha] using ha
        · simpa [lt_of_not_ge ha] using gap.resolve_left ha
  obtain ⟨agree, ok⟩ := stages (Fintype.card I)
  exact ⟨agree, fun X => ok X (by have := Finset.card_le_univ X; omega)⟩

end BallSeed
```

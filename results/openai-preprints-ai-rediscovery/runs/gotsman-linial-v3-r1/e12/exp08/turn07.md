```lean
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def pvEdge : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def pvHit (j : Fin 10) (v : Fin 16) : ℕ :=
  if v.val.testBit (pvEdge j).1.val = v.val.testBit (pvEdge j).2.val then 0 else 1

def pvReward : Fin 16 → ℕ :=
  ![0,8,8,8,10,12,12,10,10,12,12,10,10,12,12,10]

def pvLoss : Fin 16 → ℕ :=
  ![0,8,8,16,10,18,18,20,10,18,18,20,20,18,18,10]

def pvPrice : Fin 9 → Fin 10 → ℕ :=
  ![![3,3,2,0,0,2,3,3,4,3],
    ![4,0,1,3,1,3,0,4,5,2],
    ![0,2,3,3,3,3,2,2,3,2],
    ![4,3,1,0,1,3,0,1,5,5],
    ![3,0,2,3,0,3,2,5,5,0],
    ![3,3,0,2,1,1,3,5,1,4],
    ![2,1,3,2,3,0,3,4,2,3],
    ![2,3,0,3,2,1,3,5,0,4],
    ![3,3,2,0,2,3,0,0,5,5]]

theorem pvPricesValid :
    (∀ u, (∑ j, pvPrice u j) = 23) ∧
    (∀ u v, pvReward v ≤ ∑ j, pvPrice u j * pvHit j v) ∧
    (∀ t, (∃ u, (∑ j, pvPrice u j * pvHit j t) = pvReward t) ∧
          (∃ u, (∑ j, pvPrice u j * pvHit j t) = pvLoss t)) := by decide

def pvSum (r : Fin 16 → ℕ) : List (Fin 16) → ℕ
  | [] => 0
  | v :: xs => r v + pvSum r xs

def pvXor (v t : Fin 16) : Fin 16 :=
  ⟨(Nat.xor v.val t.val) % 16, Nat.mod_lt _ (by decide)⟩

def pvTag : List (Fin 16) → Fin 16
  | [] => 0
  | v :: xs => pvXor v (pvTag xs)

theorem pvParity (j : Fin 10) (xs : List (Fin 16)) :
    pvSum (pvHit j) xs % 2 = pvHit j (pvTag xs) := by
  have step : ∀ i v t, (pvHit i v % 2 + pvHit i t) % 2 =
      pvHit i (pvXor v t) := by decide
  induction xs with
  | nil =>
    exact (show ∀ i : Fin 10, 0 = pvHit i 0 by decide) j
  | cons v xs ih =>
    change (pvHit j v + pvSum (pvHit j) xs) % 2 = pvHit j (pvXor v (pvTag xs))
    rw [Nat.add_mod, ih]
    exact step j v (pvTag xs)

theorem pvCover (u : Fin 9) (xs : List (Fin 16)) :
    pvSum pvReward xs ≤ ∑ j, pvPrice u j * pvSum (pvHit j) xs := by
  induction xs with
  | nil => simp [pvSum]
  | cons v xs ih =>
    simp only [pvSum, Nat.mul_add, Finset.sum_add_distrib]
    exact Nat.add_le_add (pvPricesValid.2.1 u v) ih

theorem pvParityOpt (k : ℕ) (xs : List (Fin 16)) :
    ((∀ j, pvSum (pvHit j) xs ≤ 2*k+1) →
      pvSum pvReward xs ≤ 46*k + pvReward (pvTag xs)) ∧
    ((∀ j, pvSum (pvHit j) xs ≤ 2*k) →
      pvSum pvReward xs + pvLoss (pvTag xs) ≤ 46*k) := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (pvPricesValid.2.2 (pvTag xs)).1
    have row (j : Fin 10) : pvSum (pvHit j) xs ≤ 2*k + pvHit j (pvTag xs) := by
      have := pvParity j xs
      have := h j
      omega
    calc
      _ ≤ _ := pvCover u xs
      _ ≤ ∑ j, pvPrice u j * (2*k + pvHit j (pvTag xs)) :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (row j)
      _ = _ := by
        simp only [Nat.mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          pvPricesValid.1 u, hu] <;> ring
  · intro h
    obtain ⟨u,hu⟩ := (pvPricesValid.2.2 (pvTag xs)).2
    have row (j : Fin 10) : pvSum (pvHit j) xs + pvHit j (pvTag xs) ≤ 2*k := by
      have := pvParity j xs
      have := h j
      omega
    rw [← hu]
    calc
      _ ≤ (∑ j, pvPrice u j * pvSum (pvHit j) xs) +
            ∑ j, pvPrice u j * pvHit j (pvTag xs) :=
        Nat.add_le_add_right (pvCover u xs) _
      _ = ∑ j, pvPrice u j * (pvSum (pvHit j) xs + pvHit j (pvTag xs)) := by
        simp only [Nat.mul_add, Finset.sum_add_distrib]
      _ ≤ ∑ j, pvPrice u j * (2*k) :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (row j)
      _ = _ := by rw [← Finset.sum_mul, pvPricesValid.1 u] <;> ring

def pvOrig : List (Fin 16) := [1,2,4,8,15]

def pvCopies : ℕ → List (Fin 16) → List (Fin 16)
  | 0, xs => xs
  | k+1, xs => pvOrig ++ pvCopies k xs

theorem pvSumAppend (r : Fin 16 → ℕ) (xs ys : List (Fin 16)) :
    pvSum r (xs ++ ys) = pvSum r xs + pvSum r ys := by
  induction xs with
  | nil => simp [pvSum]
  | cons v xs ih => simp [pvSum, ih, Nat.add_assoc]

theorem pvCopiesSpec (k : ℕ) (xs : List (Fin 16)) :
    (∀ j, pvSum (pvHit j) (pvCopies k xs) = 2*k + pvSum (pvHit j) xs) ∧
    pvSum pvReward (pvCopies k xs) = 46*k + pvSum pvReward xs ∧
    pvTag (pvCopies k xs) = pvTag xs := by
  have hl : ∀ j, pvSum (pvHit j) pvOrig = 2 := by decide
  have hr : pvSum pvReward pvOrig = 46 := by decide
  have ht : ∀ t, pvXor 1 (pvXor 2 (pvXor 4 (pvXor 8 (pvXor 15 t)))) = t := by decide
  induction k with
  | zero => simp [pvCopies]
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [pvCopies, pvSumAppend, hl j, ih.1 j] <;> omega
    · rw [pvCopies, pvSumAppend, hr, ih.2.1] <;> omega
    · exact (ht (pvTag (pvCopies k xs))).trans ih.2.2

def pvOddTail (t : Fin 16) : List (Fin 16) := if t = 0 then [] else [t]

def pvEvenTail : Fin 16 → List (Fin 16) :=
  ![pvOrig,[2,4,8,15],[1,4,8,15],[4,8,15],
    [1,2,8,15],[2,8,15],[1,8,15],[1,2,4],
    [1,2,4,15],[2,4,15],[1,4,15],[1,2,8],
    [1,2,15],[1,4,8],[2,4,8],[1,2,4,8]]

theorem pvTailsAttain : ∀ t,
    ((∀ j, pvSum (pvHit j) (pvOddTail t) ≤ 1) ∧
      pvTag (pvOddTail t) = t ∧ pvSum pvReward (pvOddTail t) = pvReward t) ∧
    ((∀ j, pvSum (pvHit j) (pvEvenTail t) ≤ 2) ∧
      pvTag (pvEvenTail t) = t ∧ pvSum pvReward (pvEvenTail t) + pvLoss t = 46) := by
  decide

end
```

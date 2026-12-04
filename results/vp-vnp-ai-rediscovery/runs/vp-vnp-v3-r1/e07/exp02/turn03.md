```lean
inductive TagExpr (F V : Type) where
  | lit (c : F)
  | atom (v : V)
  | plus (p q : TagExpr F V)
  | times (p q : TagExpr F V)

inductive TagTree (F V : Type) where
  | tip (w : F ⊕ V)
  | pick (right : Bool) (t : TagTree F V)
  | fork (t u : TagTree F V)

def tagConst {F V : Type} [CommSemiring F] : TagExpr F V → F
  | .lit c => c
  | .atom _ => 0
  | .plus p q => tagConst p + tagConst q
  | .times p q => tagConst p * tagConst q

def tagPairs {F V : Type} (l r : List (TagTree F V)) : List (TagTree F V) :=
  l.flatMap fun t => r.map (TagTree.fork t)

-- Zero-degree subtrees are single scalar occurrences, not expanded circuits.
-- Both addition choices survive even when the predecessors are identical.
def tagTrees {F V : Type} [CommSemiring F] :
    TagExpr F V → ℕ → List (TagTree F V)
  | .lit c, 0 => [.tip (.inl c)]
  | .lit _, _+1 => []
  | .atom _, 0 => [.tip (.inl 0)]
  | .atom v, 1 => [.tip (.inr v)]
  | .atom _, _+2 => []
  | .plus p q, 0 => [.tip (.inl (tagConst p + tagConst q))]
  | .plus p q, k+1 =>
      ((tagTrees p (k+1)).map (TagTree.pick false)) ++
      ((tagTrees q (k+1)).map (TagTree.pick true))
  | .times p q, 0 => [.tip (.inl (tagConst p * tagConst q))]
  | .times p q, k+1 =>
      (List.range (k+2)).flatMap fun i =>
        tagPairs (tagTrees p i) (tagTrees q (k+1-i))

def tagWeight {F V R : Type} [CommSemiring F] [CommSemiring R]
    (h : F →+* R) (x : V → R) : TagTree F V → R
  | .tip (.inl c) => h c
  | .tip (.inr v) => x v
  | .pick _ t => tagWeight h x t
  | .fork t u => tagWeight h x t * tagWeight h x u

def tagFold {A R : Type} [AddMonoid R] (w : A → R) : List A → R
  | [] => 0
  | a :: l => w a + tagFold w l

theorem tagFold_append {A R : Type} [AddMonoid R] (w : A → R) (l r : List A) :
    tagFold w (l ++ r) = tagFold w l + tagFold w r := by
  induction l with
  | nil => simp [tagFold]
  | cons a l ih => simp [tagFold, ih, add_assoc]

theorem tagFold_map {A B R : Type} [AddMonoid R] (w : B → R) (f : A → B) (l : List A) :
    tagFold w (l.map f) = tagFold (fun a => w (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [tagFold, ih]

theorem tagFold_flatMap {A B R : Type} [AddMonoid R] (w : B → R)
    (f : A → List B) (l : List A) :
    tagFold w (l.flatMap f) = tagFold (fun a => tagFold w (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [tagFold, tagFold_append, ih]

theorem tagFold_scaleL {A R : Type} [CommSemiring R] (c : R) (w : A → R) (l : List A) :
    tagFold (fun a => c * w a) l = c * tagFold w l := by
  induction l with
  | nil => simp [tagFold]
  | cons a l ih => simp [tagFold, ih, mul_add]

theorem tagFold_scaleR {A R : Type} [CommSemiring R] (c : R) (w : A → R) (l : List A) :
    tagFold (fun a => w a * c) l = tagFold w l * c := by
  induction l with
  | nil => simp [tagFold]
  | cons a l ih => simp [tagFold, ih, add_mul]

theorem tagFold_pairs {F V R : Type} [CommSemiring F] [CommSemiring R]
    (h : F →+* R) (x : V → R) (l r : List (TagTree F V)) :
    tagFold (tagWeight h x) (tagPairs l r) =
      tagFold (tagWeight h x) l * tagFold (tagWeight h x) r := by
  simp only [tagPairs, tagFold_flatMap, tagFold_map, tagWeight, tagFold_scaleL, tagFold_scaleR]

theorem tagFold_range {R : Type} [AddCommMonoid R] (w : ℕ → R) (n : ℕ) :
    tagFold w (List.range n) = ∑ i ∈ Finset.range n, w i := by
  induction n with
  | zero => simp [tagFold]
  | succ n ih =>
    rw [List.range_succ, tagFold_append, ih, Finset.sum_range_succ]
    simp [tagFold]

noncomputable def tagSeries {F V R : Type} [CommSemiring F] [CommSemiring R]
    (h : F →+* R) (x : V → R) : TagExpr F V → Polynomial R
  | .lit c => Polynomial.C (h c)
  | .atom v => Polynomial.C (x v) * Polynomial.X
  | .plus p q => tagSeries h x p + tagSeries h x q
  | .times p q => tagSeries h x p * tagSeries h x q

theorem tagSeries_zero {F V R : Type} [CommSemiring F] [CommSemiring R]
    (h : F →+* R) (x : V → R) (p : TagExpr F V) :
    (tagSeries h x p).coeff 0 = h (tagConst p) := by
  induction p with
  | lit c => simp [tagSeries, tagConst]
  | atom v => simp [tagSeries, tagConst]
  | plus p q hp hq => simp [tagSeries, tagConst, hp, hq]
  | times p q hp hq => simp [tagSeries, tagConst, Polynomial.coeff_mul, hp, hq]

theorem tagTrees_zero {F V : Type} [CommSemiring F] (p : TagExpr F V) :
    tagTrees p 0 = [.tip (.inl (tagConst p))] := by
  cases p <;> rfl

-- x may already specialize each Boolean witness to 0 or 1 in the target ring.
theorem tagTrees_weighted_coeff {F V R : Type} [CommSemiring F] [CommSemiring R]
    (h : F →+* R) (x : V → R) (p : TagExpr F V) (k : ℕ) :
    tagFold (tagWeight h x) (tagTrees p k) = (tagSeries h x p).coeff k := by
  induction p generalizing k with
  | lit c =>
    cases k <;> simp [tagTrees, tagFold, tagWeight, tagSeries, Polynomial.coeff_C]
  | atom v =>
    cases k with
    | zero => simp [tagTrees, tagFold, tagWeight, tagSeries]
    | succ k =>
      cases k <;> simp [tagTrees, tagFold, tagWeight, tagSeries, Polynomial.coeff_C_mul,
        Polynomial.coeff_X]
  | plus p q hp hq =>
    cases k with
    | zero => rw [tagTrees_zero, tagSeries_zero]; simp [tagFold, tagWeight]
    | succ k =>
      simp only [tagTrees, tagFold_append, tagFold_map, tagWeight, hp, hq, tagSeries,
        Polynomial.coeff_add]
  | times p q hp hq =>
    cases k with
    | zero => rw [tagTrees_zero, tagSeries_zero]; simp [tagFold, tagWeight]
    | succ k =>
      simp only [tagTrees, tagFold_flatMap, tagFold_pairs, tagFold_range, hp, hq, tagSeries,
        Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
```

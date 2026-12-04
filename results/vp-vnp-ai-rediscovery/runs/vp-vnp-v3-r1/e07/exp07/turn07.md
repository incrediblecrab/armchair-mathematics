```lean
def wickShift {I A : Type} [DecidableEq I] [CommRing A]
    (p : I → A) (i : I) : I → A :=
  fun k => p k + if i = k then 1 else 0

theorem wickShift_comm {I A : Type} [DecidableEq I] [CommRing A]
    (p : I → A) (i j : I) :
    wickShift (wickShift p i) j = wickShift (wickShift p j) i := by
  funext k
  exact add_right_comm _ _ _

theorem wickShift_twice {I A : Type} [DecidableEq I] [CommRing A] [CharP A 2]
    (p : I → A) (i : I) : wickShift (wickShift p i) i = p := by
  funext k
  by_cases h : i = k <;> simp [wickShift, h, add_assoc, CharTwo.add_self_eq_zero]

noncomputable def wickMoment {I A : Type} [Fintype I] [DecidableEq I] [CommRing A] :
    List (I → A) → (I → A) → A
  | [], p => by classical exact if p = 0 then 1 else 0
  | b :: l, p => ∑ j, b j * wickMoment l (wickShift p j)

def wickHoles {B : Type} : List B → List (B × List B)
  | [] => []
  | b :: l => (b, l) :: (wickHoles l).map (fun q => (q.1, b :: q.2))

theorem wickSwap {B I A : Type} [Fintype I] [AddCommMonoid A]
    (l : List B) (f : B → I → A) :
    (l.map (fun q => ∑ i, f q i)).sum = ∑ i, (l.map (fun q => f q i)).sum := by
  induction l with
  | nil => simp
  | cons q l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem wickListMul {B A : Type} [CommRing A] (l : List B) (a : A) (f : B → A) :
    (l.map (fun q => a * f q)).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons q l ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

noncomputable def wickHit {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]
    (i : I) (l : List (I → A)) (p : I → A) : A :=
  ((wickHoles l).map (fun q => q.1 i * wickMoment q.2 p)).sum

theorem wickHit_cons {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]
    (i : I) (b : I → A) (l : List (I → A)) (p : I → A) :
    wickHit i (b :: l) p =
      b i * wickMoment l p + ∑ j, b j * wickHit i l (wickShift p j) := by
  have aux (q : (I → A) × List (I → A)) :
      q.1 i * (∑ j, b j * wickMoment q.2 (wickShift p j)) =
        ∑ j, b j * (q.1 i * wickMoment q.2 (wickShift p j)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  simp only [wickHit, wickHoles, List.map_cons, List.map_map, List.sum_cons]
  apply congrArg (b i * wickMoment l p + ·)
  change ((wickHoles l).map (fun q =>
    q.1 i * (∑ j, b j * wickMoment q.2 (wickShift p j)))).sum = _
  simp only [aux]
  rw [wickSwap]
  exact Finset.sum_congr rfl fun j _ =>
    wickListMul (wickHoles l) (b j) (fun q => q.1 i * wickMoment q.2 (wickShift p j))

theorem wickHit_eq {I A : Type} [Fintype I] [DecidableEq I] [CommRing A] [CharP A 2]
    (i : I) (l : List (I → A)) (p : I → A) :
    wickHit i l p = (1 + p i) * wickMoment l (wickShift p i) := by
  classical
  induction l generalizing p with
  | nil =>
    change (0 : A) = (1 + p i) * (if wickShift p i = 0 then 1 else 0)
    split_ifs with h
    · have he : p i + 1 = 0 := by simpa [wickShift] using congrFun h i
      rw [add_comm 1 (p i), he, zero_mul]
    · rw [mul_zero]
  | cons b l ih =>
    have term (j : I) :
        b j * ((1 + wickShift p j i) * wickMoment l (wickShift (wickShift p j) i)) =
          (1 + p i) * (b j * wickMoment l (wickShift (wickShift p i) j)) +
            (if j = i then b i * wickMoment l p else 0) := by
      by_cases h : j = i
      · subst j
        simp only [wickShift_twice]
        simp only [wickShift, if_pos rfl]
        ring
      · rw [wickShift_comm p j i]
        have hc : wickShift p j i = p i := by simp [wickShift, h]
        rw [hc, if_neg h, add_zero]
        ring
    rw [wickHit_cons]
    simp only [ih]
    change b i * wickMoment l p +
      (∑ j, b j * ((1 + wickShift p j i) * wickMoment l (wickShift (wickShift p j) i))) =
      (1 + p i) * ∑ j, b j * wickMoment l (wickShift (wickShift p i) j)
    have hδ : (∑ j : I, if j = i then b i * wickMoment l p else 0) =
        b i * wickMoment l p := by simp
    simp only [term, Finset.sum_add_distrib, hδ, ← Finset.mul_sum]
    rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]

theorem wick_weighted_laplace {I A : Type} [Fintype I] [DecidableEq I]
    [CommRing A] [CharP A 2] (a : I → A) (l : List (I → A)) :
    wickMoment (a :: l) 0 = ((wickHoles l).map (fun q =>
      (∑ i, a i * q.1 i) * wickMoment q.2 0)).sum := by
  have hh (i : I) : wickHit i l 0 = wickMoment l (wickShift 0 i) := by
    simpa using wickHit_eq i l (0 : I → A)
  have th (q : (I → A) × List (I → A)) :
      (∑ i, a i * q.1 i) * wickMoment q.2 0 =
        ∑ i, a i * (q.1 i * wickMoment q.2 0) := by
    simp only [Finset.sum_mul, mul_assoc]
  symm
  simp only [th]
  rw [wickSwap]
  change (∑ i, ((wickHoles l).map
    (fun q => a i * (q.1 i * wickMoment q.2 0))).sum) =
      ∑ i, a i * wickMoment l (wickShift 0 i)
  apply Finset.sum_congr rfl
  intro i _
  rw [wickListMul]
  exact congrArg (a i * ·) (hh i)
```

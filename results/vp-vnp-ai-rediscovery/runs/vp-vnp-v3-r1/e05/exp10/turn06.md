```lean
namespace CarryCost

abbrev Poly (R V : Type) [CommSemiring R] := MvPolynomial V R

def Step {R V : Type} [CommSemiring R] (s : ℕ) (l : ℕ → Poly R V) (p : Poly R V) : Prop :=
  (∃ v : V, p = X v) ∨ (∃ a : R, p = C a) ∨
    (∃ i < s, ∃ j < s, p = l i + l j) ∨ (∃ i < s, ∃ j < s, p = l i * l j)

theorem step_prefix {R V : Type} [CommSemiring R] {s : ℕ} {l l' : ℕ → Poly R V}
    {p : Poly R V} (h : Step s l p) (he : ∀ i < s, l i = l' i) : Step s l' p := by
  rcases h with hv | hc | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by rw [← he i hi, ← he j hj]; exact ha⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by rw [← he i hi, ← he j hj]; exact hm⟩))

structure Tape (R V : Type) [CommSemiring R] where
  size : ℕ
  val : ℕ → Poly R V
  valid : ∀ i < size, Step i val (val i)

abbrev Blocks (R V : Type) [CommSemiring R] (d w : ℕ) :=
  Matrix (Fin d) (Fin d) (Matrix (Fin w) (Fin w) (Poly R V))

namespace Tape

variable {R V : Type} [CommSemiring R]

def Has (l : Tape R V) (p : Poly R V) : Prop := ∃ i < l.size, l.val i = p
def Keeps (l u : Tape R V) : Prop := ∀ p, l.Has p → u.Has p
def Can (l : Tape R V) (s : ℕ) (Q : Tape R V → Prop) : Prop :=
  ∃ u, l.Keeps u ∧ u.size ≤ l.size + s ∧ Q u

theorem computes {l : Tape R V} {p : Poly R V} (h : l.Has p) : Computes p l.size :=
  ⟨l.val, l.valid, h⟩

theorem reuse {l : Tape R V} {p : Poly R V} (h : l.Has p) : l.Can 0 (fun u => u.Has p) :=
  ⟨l, fun _ hp => hp, by simp, h⟩

theorem seq {l : Tape R V} {a b : ℕ} {Q Z : Tape R V → Prop}
    (h : l.Can a Q) (g : ∀ t, l.Keeps t → Q t → t.Can b Z) : l.Can (a + b) Z := by
  obtain ⟨t, hlt, ht, hq⟩ := h
  obtain ⟨u, htu, hu, hz⟩ := g t hlt hq
  exact ⟨u, fun p hp => htu p (hlt p hp), by omega, hz⟩

theorem gate (l : Tape R V) (p : Poly R V) (h : Step l.size l.val p) :
    l.Can 1 (fun u => u.Has p) := by
  let f (i : ℕ) := if i = l.size then p else l.val i
  have he (i : ℕ) (hi : i < l.size) : l.val i = f i := by
    simp [f, Nat.ne_of_lt hi]
  let u : Tape R V := {
    size := l.size + 1
    val := f
    valid := by
      intro i hi
      by_cases e : i = l.size
      · subst i
        have hf : f l.size = p := by simp [f]
        rw [hf]
        exact step_prefix h he
      · have hi' : i < l.size := by omega
        rw [← he i hi']
        exact step_prefix (l.valid i hi') (fun j hj => he j (hj.trans hi')) }
  refine ⟨u, ?_, le_rfl, l.size, Nat.lt_succ_self _, ?_⟩
  · rintro q ⟨i, hi, hq⟩
    exact ⟨i, Nat.lt_succ_of_lt hi, (he i hi).symm.trans hq⟩
  · change f l.size = p
    simp [f]

theorem zeroGate (l : Tape R V) : l.Can 1 (fun u => u.Has 0) :=
  gate l 0 (Or.inr (Or.inl ⟨0, by simp⟩))

theorem addGate {l : Tape R V} {p q : Poly R V} (hp : l.Has p) (hq : l.Has q) :
    l.Can 1 (fun u => u.Has (p + q)) := by
  obtain ⟨i, hi, ei⟩ := hp
  obtain ⟨j, hj, ej⟩ := hq
  exact gate _ _ (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by rw [ei, ej]⟩)))

theorem mulGate {l : Tape R V} {p q : Poly R V} (hp : l.Has p) (hq : l.Has q) :
    l.Can 1 (fun u => u.Has (p * q)) := by
  obtain ⟨i, hi, ei⟩ := hp
  obtain ⟨j, hj, ej⟩ := hq
  exact gate _ _ (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by rw [ei, ej]⟩)))

def sumCost (n s : ℕ) := 1 + n * (s + 1)

theorem sumFin {n s : ℕ} (l : Tape R V) (p : Fin n → Poly R V)
    (h : ∀ t : Tape R V, l.Keeps t → ∀ i, t.Can s (fun u => u.Has (p i))) :
    l.Can (sumCost n s) (fun u => u.Has (∑ i, p i)) := by
  classical
  have aux (S : Finset (Fin n)) :
      l.Can (sumCost S.card s) (fun u => u.Has (∑ i ∈ S, p i)) := by
    induction S using Finset.induction_on with
    | empty => simpa [sumCost] using zeroGate l
    | @insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi]
      have he : sumCost (S.card + 1) s = sumCost S.card s + (s + 1) := by
        simp [sumCost, Nat.add_mul, Nat.add_assoc]
      rw [he]
      apply seq ih
      intro t ht hS
      apply seq (h t ht i)
      intro u hu hp
      exact addGate hp (hu _ hS)
  simpa using aux Finset.univ

theorem batch {I : Type} [Fintype I] (l : Tape R V) (s : ℕ) (p : I → Poly R V)
    (h : ∀ t : Tape R V, l.Keeps t → ∀ i, t.Can s (fun u => u.Has (p i))) :
    l.Can (Fintype.card I * s) (fun u => ∀ i, u.Has (p i)) := by
  classical
  have aux (S : Finset I) : l.Can (S.card * s) (fun u => ∀ i ∈ S, u.Has (p i)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨l, fun _ hp => hp, by simp, by simp⟩
    | @insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
      apply seq ih
      intro t ht hS
      obtain ⟨u, hu, hs, hp⟩ := h t ht i
      refine ⟨u, hu, hs, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hp
      · exact hu _ (hS j hj)
  obtain ⟨u, he, hs, hu⟩ := aux Finset.univ
  exact ⟨u, he, hs, fun i => hu i (Finset.mem_univ _)⟩

def Available {d w : ℕ} (l : Tape R V) (A : Blocks R V d w) : Prop :=
  ∀ i j x y, l.Has (A i j x y)

def blockCost (d w : ℕ) := (d * d) * (w * w) * sumCost d (sumCost w 1)

theorem blockMul {d w : ℕ} (l : Tape R V) (A B : Blocks R V d w)
    (ha : Available l A) (hb : Available l B) :
    l.Can (blockCost d w) (fun t => Available t (A * B)) := by
  classical
  let p (z : (Fin d × Fin d) × (Fin w × Fin w)) := (A * B) z.1.1 z.1.2 z.2.1 z.2.2
  have h := batch l (sumCost d (sumCost w 1)) p (fun t ht z => by
    simp only [p, Matrix.mul_apply, Matrix.sum_apply]
    apply sumFin
    intro q hq k
    apply sumFin
    intro u hu b
    exact mulGate (hu _ (hq _ (ht _ (ha z.1.1 k z.2.1 b))))
      (hu _ (hq _ (ht _ (hb k z.1.2 b z.2.2)))))
  obtain ⟨u, he, hs, hu⟩ := h
  exact ⟨u, he, by simpa [blockCost] using hs, fun i j x y => hu ((i,j),(x,y))⟩

theorem blockProd {d w : ℕ} (l : Tape R V) (fs : List (Blocks R V d w))
    (h0 : l.Has 0) (h1 : l.Has 1) (hf : ∀ A ∈ fs, Available l A) :
    l.Can (fs.length * blockCost d w) (fun t => Available t fs.prod) := by
  classical
  induction fs with
  | nil =>
    refine ⟨l, fun _ hp => hp, by simp, ?_⟩
    intro i j x y
    by_cases e : i = j <;> by_cases f : x = y <;>
      simp [Matrix.one_apply, e, f, h0, h1]
  | cons A fs ih =>
    rw [List.length_cons, Nat.add_mul, Nat.one_mul, List.prod_cons]
    apply seq (ih (fun B hB => hf B (List.mem_cons_of_mem _ hB)))
    intro t ht hfs
    exact blockMul t A fs.prod (fun i j x y => ht _ (hf A (by simp) i j x y)) hfs

def readCost (d w : ℕ) := sumCost w (sumCost w (sumCost d 0 + 1) + 1)

noncomputable def scalar {d w : ℕ} (a b : Fin w → Poly R V) (M : Blocks R V d w) :=
  ∑ x, a x * ∑ y, (Matrix.trace M) x y * b y

theorem readTrace {d w : ℕ} (l : Tape R V) (a b : Fin w → Poly R V) (M : Blocks R V d w)
    (ha : ∀ x, l.Has (a x)) (hb : ∀ y, l.Has (b y)) (hm : Available l M) :
    l.Can (readCost d w) (fun t => t.Has (scalar a b M)) := by
  unfold readCost scalar
  apply sumFin
  intro t ht x
  apply seq (Q := fun q => q.Has (∑ y, (Matrix.trace M) x y * b y))
  · apply sumFin
    intro q hq y
    apply seq (Q := fun u => u.Has ((Matrix.trace M) x y))
    · change q.Can (sumCost d 0) (fun u => u.Has ((∑ i : Fin d, M i i) x y))
      simp only [Matrix.sum_apply]
      apply sumFin
      intro u hu i
      exact reuse (hu _ (hq _ (ht _ (hm i i x y))))
    · intro u hu hp
      exact mulGate hp (hu _ (hq _ (ht _ (hb y))))
  · intro q hq hp
    exact mulGate (hq _ (ht _ (ha x))) hp

theorem contractedProduct {d w : ℕ} (l : Tape R V) (fs : List (Blocks R V d w))
    (a b : Fin w → Poly R V) (h0 : l.Has 0) (h1 : l.Has 1)
    (hf : ∀ A ∈ fs, Available l A) (ha : ∀ x, l.Has (a x)) (hb : ∀ y, l.Has (b y)) :
    ∃ s ≤ l.size + (fs.length * blockCost d w + readCost d w),
      Computes (scalar a b fs.prod) s := by
  have h := seq (blockProd l fs h0 h1 hf) (fun t ht hm =>
    readTrace t a b fs.prod (fun x => ht _ (ha x)) (fun y => ht _ (hb y)) hm)
  obtain ⟨u, _, hs, hu⟩ := h
  exact ⟨u.size, hs, computes hu⟩

end Tape
end CarryCost
```

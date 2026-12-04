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

namespace Tape

variable {R V : Type} [CommSemiring R]

def Has (l : Tape R V) (p : Poly R V) : Prop := ∃ i < l.size, l.val i = p
def Keeps (l u : Tape R V) : Prop := ∀ p, l.Has p → u.Has p
def Can (l : Tape R V) (s : ℕ) (Q : Tape R V → Prop) : Prop :=
  ∃ u, l.Keeps u ∧ u.size ≤ l.size + s ∧ Q u

theorem computes {l : Tape R V} {p : Poly R V} (h : l.Has p) : Computes p l.size :=
  ⟨l.val, l.valid, h⟩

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
  obtain ⟨i, hi, ←⟩ := hp
  obtain ⟨j, hj, ←⟩ := hq
  exact gate _ _ (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, rfl⟩)))

theorem mulGate {l : Tape R V} {p q : Poly R V} (hp : l.Has p) (hq : l.Has q) :
    l.Can 1 (fun u => u.Has (p * q)) := by
  obtain ⟨i, hi, ←⟩ := hp
  obtain ⟨j, hj, ←⟩ := hq
  exact gate _ _ (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩)))

theorem dot {I : Type} [Fintype I] (l : Tape R V) (a b : I → Poly R V)
    (ha : ∀ i, l.Has (a i)) (hb : ∀ i, l.Has (b i)) :
    l.Can (1 + 2 * Fintype.card I) (fun u => u.Has (∑ i, a i * b i)) := by
  classical
  suffices hh : ∀ S : Finset I, l.Can (1 + 2 * S.card)
      (fun u => u.Has (∑ i ∈ S, a i * b i)) by exact hh Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using zeroGate l
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi]
    have he : 1 + 2 * (S.card + 1) = (1 + 2 * S.card) + (1 + 1) := by omega
    rw [he]
    apply seq ih
    intro t ht hs
    apply seq (mulGate (ht _ (ha i)) (ht _ (hb i)))
    intro u hu hp
    exact addGate hp (hu _ hs)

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

theorem matrixGate {I : Type} [Fintype I] (l : Tape R V) (A B : Matrix I I (Poly R V))
    (ha : ∀ i j, l.Has (A i j)) (hb : ∀ i j, l.Has (B i j)) :
    l.Can ((Fintype.card I * Fintype.card I) * (1 + 2 * Fintype.card I))
      (fun t => ∀ i j, t.Has ((A * B) i j)) := by
  classical
  let p (z : I × I) := (A * B) z.1 z.2
  have h := batch l (1 + 2 * Fintype.card I) p (fun t ht z => by
    dsimp only [p]
    rw [Matrix.mul_apply]
    exact dot t _ _ (fun k => ht _ (ha z.1 k)) (fun k => ht _ (hb k z.2)))
  obtain ⟨u, he, hs, hu⟩ := h
  exact ⟨u, he, by simpa using hs, fun i j => hu (i,j)⟩

end Tape
end CarryCost
```

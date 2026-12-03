```lean
namespace UniversalVerifier

structure Weights (I A : Type) where
  bias : ℕ → A
  input : ℕ → I → A
  lin : ℕ → ℕ → A
  quad : ℕ → ℕ → ℕ → A

def Weights.transport {I A B : Type} (w : Weights I A) (φ : A → B) : Weights I B where
  bias t := φ (w.bias t)
  input t v := φ (w.input t v)
  lin t i := φ (w.lin t i)
  quad t i j := φ (w.quad t i j)

-- Index k stores homogeneous degree k+1; the bias is stored separately.
def newLayer {I A : Type} [Fintype I] [CommSemiring A]
    (w : Weights I A) (x : I → A) (t : ℕ) (H : ℕ → ℕ → A) (k : ℕ) : A :=
  (if k = 0 then ∑ v, w.input t v * x v else 0) +
    (∑ i ∈ Finset.range t, w.lin t i * H i k) +
    ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t,
      w.quad t i j * ∑ a ∈ Finset.range k, H i a * H j (k - 1 - a)

def history {I A : Type} [Fintype I] [CommSemiring A]
    (w : Weights I A) (x : I → A) : ℕ → (ℕ → ℕ → A)
  | 0 => fun _ _ => 0
  | t + 1 => fun i k =>
      if i = t then newLayer w x t (history w x t) k else history w x t i k

theorem history_map {I A B : Type} [Fintype I] [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (w : Weights I A) (x : I → A) (t i k : ℕ) :
    φ (history w x t i k) =
      history (w.transport φ) (fun v => φ (x v)) t i k := by
  induction t generalizing i k with
  | zero => simp [history]
  | succ t ih =>
    by_cases hi : i = t
    · subst i
      by_cases hk : k = 0 <;>
        simp [history, newLayer, Weights.transport, hk, map_sum, ih]
    · simp [history, hi, ih]

theorem sum_degree_le {J V R : Type} [CommSemiring R]
    (s : Finset J) (p : J → MvPolynomial V R) (D : ℕ)
    (h : ∀ i ∈ s, (p i).totalDegree ≤ D) :
    (∑ i ∈ s, p i).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem history_degree {I V R : Type} [Fintype I] [CommSemiring R]
    (w : Weights I (MvPolynomial V R)) (x : I → MvPolynomial V R)
    (hx : ∀ v, (x v).totalDegree ≤ 1)
    (hu : ∀ t v, (w.input t v).totalDegree ≤ 1)
    (hl : ∀ t i, (w.lin t i).totalDegree ≤ 1)
    (hq : ∀ t i j, (w.quad t i j).totalDegree ≤ 1) (t i k : ℕ) :
    (history w x t i k).totalDegree ≤ (t + 1) * (k + 1) := by
  classical
  induction t generalizing i k with
  | zero => simp [history]
  | succ t ih =>
    have hinc : 1 + (t + 1) * (k + 1) ≤ (t + 2) * (k + 1) := by nlinarith
    by_cases hi : i = t
    · subst i
      simp only [history, if_pos rfl, newLayer]
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · apply (MvPolynomial.totalDegree_add _ _).trans
        apply max_le
        · split
          · apply sum_degree_le
            intro v _
            exact (MvPolynomial.totalDegree_mul _ _).trans
              ((Nat.add_le_add (hu t v) (hx v)).trans (by nlinarith))
          · simp
        · apply sum_degree_le
          intro j _
          exact (MvPolynomial.totalDegree_mul _ _).trans
            ((Nat.add_le_add (hl t j) (ih j k)).trans hinc)
      · apply sum_degree_le
        intro u _
        apply sum_degree_le
        intro v _
        refine (MvPolynomial.totalDegree_mul _ _).trans
          ((Nat.add_le_add (hq t u v) ?_).trans hinc)
        apply sum_degree_le
        intro a ha
        have ha' := Finset.mem_range.mp ha
        have hsplit : (a + 1) + (k - 1 - a + 1) = k + 1 := by omega
        calc
          _ ≤ (history w x t u a).totalDegree +
              (history w x t v (k - 1 - a)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
          _ ≤ (t + 1) * (a + 1) + (t + 1) * (k - 1 - a + 1) :=
            Nat.add_le_add (ih u a) (ih v (k - 1 - a))
          _ = (t + 1) * (k + 1) := by rw [← Nat.mul_add, hsplit]
    · simp only [history, if_neg hi]
      exact (ih i k).trans (by nlinarith)

end UniversalVerifier
```

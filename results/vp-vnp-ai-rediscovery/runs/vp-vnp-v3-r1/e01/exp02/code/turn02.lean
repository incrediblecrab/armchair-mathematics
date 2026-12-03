import Mathlib

open MvPolynomial

namespace Problem

def Computes {R : Type} {V : Type} [CommSemiring R] (f : MvPolynomial V R) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R,
    (∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < s, l k = f

structure Family (F : Type) [CommSemiring F] where
  vars : ℕ → Type
  [fin : ∀ n, Fintype (vars n)]
  poly : ∀ n, MvPolynomial (vars n) F

attribute [instance] Family.fin

def VP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧ (f.poly n).totalDegree ≤ n ^ a + a ∧
    Computes (f.poly n) (n ^ a + a)}

def VNP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) F),
    ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F ∧
      ∀ n, f.poly n = ∑ e : Fin (r n) → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) (g n)}

def P : Prop := ∀ (F : Type) [Field F], VP F ⊂ VNP F


open scoped BigOperators

namespace HPPath

variable {I A : Type*}

def Good (b : I × I → Bool) : Prop :=
  (∀ i, ∃! v, b (i, v) = true) ∧ (∀ v, ∃! i, b (i, v) = true)

theorem unique_iff_oneHot (z : I → Bool) :
    (∃! j, z j = true) ↔ ∃ j, z j = true ∧ ∀ k, k ≠ j → z k = false := by
  constructor
  · rintro ⟨j, hj, hu⟩
    refine ⟨j, hj, fun k hkj => ?_⟩
    cases hk : z k with
    | false => rfl
    | true => exact (hkj (hu k hk)).elim
  · rintro ⟨j, hj, ho⟩
    refine ⟨j, hj, ?_⟩
    intro k hk
    by_contra hkj
    simpa [hk] using ho k hkj

variable [DecidableEq I]

def mat (σ : Equiv.Perm I) (p : I × I) : Bool :=
  decide (σ p.1 = p.2)

theorem mat_injective : Function.Injective (mat (I := I)) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have hi : mat σ (i, σ i) = true := by simp [mat]
  rw [h] at hi
  exact (of_decide_eq_true hi : τ i = σ i).symm

theorem good_mat (σ : Equiv.Perm I) : Good (mat σ) := by
  constructor
  · intro i
    refine ⟨σ i, by simp [mat], ?_⟩
    intro v hv
    exact (of_decide_eq_true hv : σ i = v).symm
  · intro v
    refine ⟨σ.symm v, by simp [mat], ?_⟩
    intro i hi
    apply σ.injective
    simpa using (of_decide_eq_true hi : σ i = v)

theorem good_iff (b : I × I → Bool) : Good b ↔ ∃ σ, b = mat σ := by
  classical
  constructor
  · rintro ⟨hr, hc⟩
    let f (i : I) : I := (hr i).exists.choose
    have hf (i : I) : b (i, f i) = true := (hr i).exists.choose_spec
    have hu {i v : I} (h : b (i, v) = true) : v = f i :=
      (hr i).unique h (hf i)
    have bij : Function.Bijective f := by
      constructor
      · intro i j hij
        exact (hc (f j)).unique (hij ▸ hf i) (hf j)
      · intro v
        obtain ⟨i, hi⟩ := (hc v).exists
        exact ⟨i, (hu hi).symm⟩
    refine ⟨Equiv.ofBijective f bij, ?_⟩
    funext p
    obtain ⟨i, v⟩ := p
    change b (i, v) = decide (f i = v)
    by_cases hv : f i = v
    · subst v
      simpa using hf i
    · have hb : b (i, v) = false := by
        cases h : b (i, v) with
        | false => rfl
        | true => exact (hv (hu h).symm).elim
      simp [hv, hb]
  · rintro ⟨σ, rfl⟩
    exact good_mat σ

variable [Fintype I]

def edge [CommSemiring A] (y x : I × I → A) (i j : I) : A :=
  ∑ u, ∑ v, y (i, u) * x (u, v) * y (j, v)

theorem edge_mat [CommSemiring A] (σ : Equiv.Perm I) (x : I × I → A) (i j : I) :
    edge (fun p => if mat σ p then 1 else 0) x i j = x (σ i, σ j) := by
  unfold edge
  rw [Finset.sum_eq_single (σ i)]
  · rw [Finset.sum_eq_single (σ j)]
    · simp [mat]
    · intro v _ hv
      simp [mat, Ne.symm hv]
    · simp
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro v _
    simp [mat, Ne.symm hu]
  · simp

theorem sum_supported [AddCommMonoid A]
    (G : (I × I → Bool) → A) (w : Equiv.Perm I → A)
    (hon : ∀ σ, G (mat σ) = w σ) (hoff : ∀ b, ¬ Good b → G b = 0) :
    (∑ b, G b) = ∑ σ, w σ := by
  classical
  calc
    (∑ b, G b) = ∑ b, ∑ σ : Equiv.Perm I, if b = mat σ then w σ else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hg : Good b
      · obtain ⟨σ, rfl⟩ := (good_iff b).mp hg
        simpa [(mat_injective (I := I)).eq_iff] using hon σ
      · have hb : ∀ σ : Equiv.Perm I, b ≠ mat σ := by
          rintro σ rfl
          exact hg (good_mat σ)
        simp [hoff b hg, hb]
    _ = ∑ σ, w σ := by
      rw [Finset.sum_comm]
      simp

end HPPath



end Problem

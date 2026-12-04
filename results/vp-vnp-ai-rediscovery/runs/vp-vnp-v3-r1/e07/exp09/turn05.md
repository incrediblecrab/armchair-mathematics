```lean
section HCMarked

def hcMark {ι R : Type} [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (u v : ι) (t : R) : Matrix ι ι R :=
  fun i j => A i j + if i = u ∧ j = v then t else 0

theorem hcMark_det_fin {R : Type} [CommRing R] [CharP R 2] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (u v : Fin (n+1)) (t : R) :
    (hcMark A u v t).det = A.det + t * (A.submatrix u.succAbove v.succAbove).det := by
  classical
  have hminor (k : Fin (n+1)) :
      (hcMark A u v t).submatrix u.succAbove k.succAbove =
        A.submatrix u.succAbove k.succAbove := by
    ext i j
    simp [Matrix.submatrix, hcMark, Fin.succAbove_ne]
  rw [Matrix.det_succ_row _ u, Matrix.det_succ_row A u]
  simp only [hminor, CharTwo.neg_eq (1 : R), one_pow, one_mul, hcMark,
    true_and, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp

def hcPre {I : Type} {k : ℕ} (a : I) (f : Fin k → I) : Fin (k+1) → I :=
  Fin.cons a f

@[simp] theorem hcPre_zero {I : Type} {k : ℕ} (a : I) (f : Fin k → I) :
    hcPre a f 0 = a := rfl

@[simp] theorem hcPre_succ {I : Type} {k : ℕ} (a : I) (f : Fin k → I) (i : Fin k) :
    hcPre a f i.succ = f i := rfl

variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]

noncomputable def hcTail (s : Finset I) (i : Fin s.card) : Option (Option I) :=
  some (some (s.equivFin.symm i).val)

noncomputable def hcBoth (s : Finset I) : Fin (s.card+2) → Option (Option I) :=
  hcPre none (hcPre (some none) (hcTail s))

def hcMinor {k : ℕ} (A : Matrix (Option (Option I)) (Option (Option I)) R)
    (f : Fin k → Option (Option I)) : R := (A.submatrix f f).det

noncomputable def hcRootSum (A : Matrix (Option (Option I)) (Option (Option I)) R) : R :=
  ∑ s : Finset I,
    (hcMinor A (hcPre none (hcTail s)) * hcMinor A (hcPre (some none) (hcTail sᶜ)) +
     hcMinor A (hcBoth s) * hcMinor A (hcTail sᶜ))

noncomputable def hcAligned (A : Matrix (Option (Option I)) (Option (Option I)) R) : R :=
  ∑ s : Finset I,
    (A.submatrix (hcPre (some none) (hcTail s)) (hcPre none (hcTail s))).det *
      hcMinor A (hcTail sᶜ)

theorem hcMinor_miss (A : Matrix (Option (Option I)) (Option (Option I)) R)
    {k : ℕ} (f : Fin k → Option (Option I)) (t : R)
    (h : ∀ i j, ¬ (f i = none ∧ f j = some none)) :
    hcMinor (hcMark A none (some none) t) f = hcMinor A f := by
  unfold hcMinor
  congr 1
  ext i j
  simp [Matrix.submatrix, hcMark, h]

theorem hcMinor_both [CharP R 2] (A : Matrix (Option (Option I)) (Option (Option I)) R)
    (s : Finset I) (t : R) :
    hcMinor (hcMark A none (some none) t) (hcBoth s) =
      hcMinor A (hcBoth s) + t *
        (A.submatrix (hcPre (some none) (hcTail s)) (hcPre none (hcTail s))).det := by
  let v : Fin (s.card+2) := (0 : Fin (s.card+1)).succ
  have hr (i : Fin (s.card+2)) : hcBoth s i = none ↔ i = 0 := by
    refine Fin.cases (iff_of_true rfl rfl) (fun j => ?_) i
    refine Fin.cases ?_ (fun k => ?_) j
    · exact iff_of_false (by intro h; cases h) (Fin.succ_ne_zero _)
    · exact iff_of_false (by intro h; cases h) (Fin.succ_ne_zero _)
  have hc (i : Fin (s.card+2)) : hcBoth s i = some none ↔ i = v := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact iff_of_false (by intro h; cases h) (Ne.symm (Fin.succ_ne_zero _))
    · refine Fin.cases (iff_of_true rfl rfl) (fun k => ?_) j
      refine iff_of_false ?_ ?_
      · change some (some _) ≠ some none
        simp
      · intro h
        have hh := congrArg Fin.val h
        change k.val + 1 + 1 = 0 + 1 at hh
        omega
  have hhit : (hcMark A none (some none) t).submatrix (hcBoth s) (hcBoth s) =
      hcMark (A.submatrix (hcBoth s) (hcBoth s)) 0 v t := by
    ext i j
    simp [hcMark, Matrix.submatrix, hr, hc]
  have hcol (i : Fin (s.card+1)) :
      hcBoth s (v.succAbove i) = hcPre none (hcTail s) i := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [v, hcBoth]
  unfold hcMinor
  rw [hhit, hcMark_det_fin]
  congr 2
  congr 1
  ext i j
  change A (hcBoth s ((0 : Fin (s.card+2)).succAbove i)) (hcBoth s (v.succAbove j)) = _
  rw [hcol, Fin.zero_succAbove]
  <;> rfl

theorem hcRootSum_mark [CharP R 2] (A : Matrix (Option (Option I)) (Option (Option I)) R)
    (t : R) : hcRootSum (hcMark A none (some none) t) = hcRootSum A + t * hcAligned A := by
  classical
  have hu (s : Finset I) : ∀ i, hcPre none (hcTail s) i ≠ some none := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [hcTail]
  have hv (s : Finset I) : ∀ i, hcPre (some none) (hcTail s) i ≠ none := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [hcTail]
  unfold hcRootSum hcAligned
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [hcMinor_miss A _ t (fun _ j h => hu s j h.2),
      hcMinor_miss A _ t (fun i _ h => hv sᶜ i h.1),
      hcMinor_both, hcMinor_miss A (hcTail sᶜ) t (fun _ _ h => by simp [hcTail] at h)]
  ring

end HCMarked
```

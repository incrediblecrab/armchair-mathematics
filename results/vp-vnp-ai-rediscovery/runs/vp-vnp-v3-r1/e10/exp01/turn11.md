```lean
namespace LBMatrix

def dot {H K : Type} [Fintype H] [Field K] (a v : H → K) : K := ∑ h, a h * v h

def KerEq {K I Q : Type} [Field K] [Fintype I] [Fintype Q]
    (μ : K) (O : I → (I ⊕ Q) → K) (L R : Q → (I ⊕ Q) → K)
    (lp rt : Q → K) (v : (I ⊕ Q) → K) : Prop :=
  (∀ i, dot (O i) v = μ * v (.inl i)) ∧
    ∀ j, v (.inr j) = rt j * dot (L j) v + lp j * dot (R j) v

end LBMatrix

namespace LBFinite

open LBMatrix

structure Aff (K H : Type) where
  bias : K
  wt : H → K

noncomputable def realize {K H I : Type} [Field K] [Fintype H] (a : Aff K H)
    (Y : H → MvPolynomial I K) : MvPolynomial I K :=
  C a.bias + ∑ h, C (a.wt h) * Y h

structure Tape (K I : Type) [Field K] [Fintype I] (q : ℕ)
    (f : I → MvPolynomial I K) where
  z : Fin q → MvPolynomial I K
  L : Fin q → Aff K (I ⊕ Fin q)
  R : Fin q → Aff K (I ⊕ Fin q)
  O : I → Aff K (I ⊕ Fin q)
  earlier : ∀ t j, t ≤ j → (L t).wt (.inr j) = 0 ∧ (R t).wt (.inr j) = 0
  gate : ∀ t, z t = realize (L t) (Sum.elim X z) * realize (R t) (Sum.elim X z)
  output : ∀ i, realize (O i) (Sum.elim X z) = f i

theorem affine_diff {K H I : Type} [Field K] [Fintype H] (a : Aff K H)
    (Y : H → MvPolynomial I K) (p t : I → K) :
    eval p (realize a Y) - eval t (realize a Y) =
      dot a.wt (fun h => eval p (Y h) - eval t (Y h)) := by
  simp only [realize, dot, map_add, map_sum, map_mul, eval_C, mul_sub,
    Finset.sum_sub_distrib]
  ring

noncomputable def dir {K I : Type} [Field K] [Fintype I] (p v : I → K)
    (f : MvPolynomial I K) : K :=
  ∑ i, eval p (pderiv i f) * v i

theorem dir_X {K I : Type} [Field K] [Fintype I] (p v : I → K) (j : I) :
    dir p v (X j) = v j := by
  classical
  unfold dir
  rw [Finset.sum_eq_single j]
  · simp [pderiv_X]
  · intro i _ hij
    simp [pderiv_X, Pi.single_eq_of_ne hij.symm]
  · simp

theorem dir_C {K I : Type} [Field K] [Fintype I] (p v : I → K) (a : K) :
    dir p v (C a) = 0 := by simp [dir]

theorem dir_add {K I : Type} [Field K] [Fintype I] (p v : I → K)
    (f g : MvPolynomial I K) : dir p v (f + g) = dir p v f + dir p v g := by
  simp [dir, add_mul, Finset.sum_add_distrib]

theorem dir_mul {K I : Type} [Field K] [Fintype I] (p v : I → K)
    (f g : MvPolynomial I K) : dir p v (f * g) =
      eval p f * dir p v g + eval p g * dir p v f := by
  simp only [dir, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem dir_sum {K I H : Type} [Field K] [Fintype I] [Fintype H] (p v : I → K)
    (Y : H → MvPolynomial I K) : dir p v (∑ h, Y h) = ∑ h, dir p v (Y h) := by
  simp only [dir, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem dir_aff {K H I : Type} [Field K] [Fintype H] [Fintype I] (a : Aff K H)
    (Y : H → MvPolynomial I K) (p v : I → K) :
    dir p v (realize a Y) = dot a.wt (fun h => dir p v (Y h)) := by
  simp [realize, dot, dir_add, dir_C, dir_sum, dir_mul]

theorem dot_earlier {K I : Type} [Field K] [Fintype I] {q : ℕ}
    (a : Aff K (I ⊕ Fin q)) (t : Fin q) (ha : ∀ j, t ≤ j → a.wt (.inr j) = 0)
    {v w : I ⊕ Fin q → K} (hi : ∀ i, v (.inl i) = w (.inl i))
    (hj : ∀ j < t, v (.inr j) = w (.inr j)) : dot a.wt v = dot a.wt w := by
  unfold dot
  apply Finset.sum_congr rfl
  rintro (i | j) _
  · rw [hi]
  · by_cases h : j < t
    · rw [hj j h]
    · simp [ha j (le_of_not_gt h)]

theorem dir_X_pow {K I : Type} [Field K] [Fintype I] (p v : I → K) (i : I) (m : ℕ) :
    dir p v ((X i)^m) = ((m : K) * p i ^ (m-1)) * v i := by
  induction m with
  | zero => simp [dir]
  | succ m ih =>
    rw [pow_succ, dir_mul, dir_X, ih, map_pow, eval_X]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      ring

theorem tape_kernels {K I S : Type} [Field K] [Fintype I] {q n : ℕ}
    (T : Tape K I q (fun i => (X i)^n))
    (x : S → I → K) (hinj : Function.Injective x) (μ b : K)
    (hfiber : ∀ p i, x p i ^ n = μ * x p i + b)
    (hsep : ∀ p i, (n : K) * x p i ^ (n-1) - μ ≠ 0) :
    ∃ left right : S → Fin q → K,
      (∀ t v, KerEq μ (fun i => (T.O i).wt) (fun j => (T.L j).wt)
        (fun j => (T.R j).wt) (left t) (right t) v → v = 0) ∧
      ∀ p t : S, p ≠ t → ∃ v, v ≠ 0 ∧ KerEq μ (fun i => (T.O i).wt)
        (fun j => (T.L j).wt) (fun j => (T.R j).wt) (left p) (right t) v := by
  classical
  let Y : I ⊕ Fin q → MvPolynomial I K := Sum.elim X T.z
  let E (p : S) (a : Aff K (I ⊕ Fin q)) := eval (x p) (realize a Y)
  refine ⟨fun p j => E p (T.L j), fun p j => E p (T.R j), ?_, ?_⟩
  · intro p v hv
    let u (i : I) := v (.inl i)
    let w (a : I ⊕ Fin q) := dir (x p) u (Y a)
    have hbase (i : I) : v (.inl i) = w (.inl i) := (dir_X (x p) u i).symm
    have aux : ∀ m : ℕ, ∀ j : Fin q, j.val < m → v (.inr j) = w (.inr j) := by
      intro m
      induction m with
      | zero => intro j hj; omega
      | succ m ih =>
        intro j hj
        have prev (k : Fin q) (hk : k < j) : v (.inr k) = w (.inr k) := by
          apply ih
          change k.val < j.val at hk
          omega
        have hl := dot_earlier (T.L j) j (fun k h => (T.earlier j k h).1) hbase prev
        have hr := dot_earlier (T.R j) j (fun k h => (T.earlier j k h).2) hbase prev
        rw [hv.2 j, hl, hr]
        change E p (T.R j) * dot (T.L j).wt w + E p (T.L j) * dot (T.R j).wt w =
          dir (x p) u (T.z j)
        rw [T.gate j, dir_mul]
        change E p (T.R j) * dot (T.L j).wt w + E p (T.L j) * dot (T.R j).wt w =
          E p (T.L j) * dir (x p) u (realize (T.R j) Y) +
          E p (T.R j) * dir (x p) u (realize (T.L j) Y)
        rw [dir_aff, dir_aff]
        exact add_comm _ _
    have hvw : v = w := by
      funext a
      cases a with
      | inl i => exact hbase i
      | inr j => exact aux q j j.isLt
    have hu : u = 0 := by
      funext i
      have eqn : ((n : K) * x p i ^ (n-1)) * u i = μ * u i := calc
        _ = dir (x p) u ((X i)^n) := (dir_X_pow _ _ _ _).symm
        _ = dir (x p) u (realize (T.O i) Y) := congrArg _ (T.output i).symm
        _ = dot (T.O i).wt w := dir_aff _ _ _ _
        _ = dot (T.O i).wt v := congrArg _ hvw.symm
        _ = _ := hv.1 i
      have hz : ((n : K) * x p i ^ (n-1) - μ) * u i = 0 := by linear_combination eqn
      exact (mul_eq_zero.mp hz).resolve_left (hsep p i)
    rw [hvw]
    funext a
    simp [w, hu, dir]
  · intro p t hpt
    let δ (a : I ⊕ Fin q) := eval (x p) (Y a) - eval (x t) (Y a)
    have hD (a : Aff K (I ⊕ Fin q)) : dot a.wt δ = E p a - E t a :=
      (affine_diff a Y (x p) (x t)).symm
    have hinput (i : I) : δ (.inl i) = x p i - x t i := by simp [δ, Y]
    refine ⟨δ, ?_, ?_, ?_⟩
    · intro hz
      apply hpt
      apply hinj
      funext i
      apply sub_eq_zero.mp
      exact (hinput i).symm.trans (congrFun hz (.inl i))
    · intro i
      rw [hD, hinput]
      change eval (x p) (realize (T.O i) (Sum.elim X T.z)) -
        eval (x t) (realize (T.O i) (Sum.elim X T.z)) = _
      rw [T.output i]
      simp only [map_pow, eval_X, hfiber]
      ring
    · intro j
      rw [hD, hD]
      change eval (x p) (T.z j) - eval (x t) (T.z j) = _
      rw [T.gate j]
      simp only [map_mul]
      change E p (T.L j) * E p (T.R j) - E t (T.L j) * E t (T.R j) = _
      ring

end LBFinite
```

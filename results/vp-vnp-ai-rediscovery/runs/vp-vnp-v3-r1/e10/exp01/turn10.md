```lean
namespace LBMatrix

variable {K I Q S : Type} [Field K] [Fintype I] [Fintype Q]
  [DecidableEq I] [DecidableEq Q]

def dot {H : Type} [Fintype H] (a v : H → K) : K := ∑ h, a h * v h

def unitRow {H : Type} [DecidableEq H] (j h : H) : K := if h = j then 1 else 0

theorem dot_unit {H : Type} [Fintype H] [DecidableEq H] (j : H) (v : H → K) :
    dot (unitRow j) v = v j := by
  classical
  simp [dot, unitRow, ite_mul]

theorem dot_sub {H : Type} [Fintype H] (a b v : H → K) :
    dot (fun j => a j - b j) v = dot a v - dot b v := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

theorem dot_scale {H : Type} [Fintype H] (c : K) (a v : H → K) :
    dot (fun j => c * a j) v = c * dot a v := by
  simp [dot, Finset.mul_sum, mul_assoc]

def KerEq (μ : K) (O : I → (I ⊕ Q) → K) (L R : Q → (I ⊕ Q) → K)
    (lp rt : Q → K) (v : (I ⊕ Q) → K) : Prop :=
  (∀ i, dot (O i) v = μ * v (.inl i)) ∧
    ∀ j, v (.inr j) = rt j * dot (L j) v + lp j * dot (R j) v

def mat (μ : K) (O : I → (I ⊕ Q) → K) (L R : Q → (I ⊕ Q) → K)
    (lp rt : Q → K) : Matrix (I ⊕ Q) (I ⊕ Q) K :=
  fun a e => match e with
    | .inl i => O i a - μ * unitRow (.inl i) a
    | .inr j => unitRow (.inr j) a - rt j * L j a - lp j * R j a

theorem mat_kernel (μ : K) (O : I → (I ⊕ Q) → K) (L R : Q → (I ⊕ Q) → K)
    (lp rt : Q → K) (v : (I ⊕ Q) → K) :
    (mat μ O L R lp rt).transpose.mulVec v = 0 ↔ KerEq μ O L R lp rt v := by
  have hi (i : I) : (mat μ O L R lp rt).transpose.mulVec v (.inl i) =
      dot (O i) v - μ * v (.inl i) := by
    change dot (fun a => O i a - μ * unitRow (.inl i) a) v = _
    rw [dot_sub, dot_scale, dot_unit]
  have hj (j : Q) : (mat μ O L R lp rt).transpose.mulVec v (.inr j) =
      v (.inr j) - rt j * dot (L j) v - lp j * dot (R j) v := by
    change dot (fun a => unitRow (.inr j) a - rt j * L j a - lp j * R j a) v = _
    rw [dot_sub, dot_sub, dot_unit, dot_scale, dot_scale]
  constructor
  · intro h
    constructor
    · intro i
      exact sub_eq_zero.mp ((hi i).symm.trans (congrFun h (.inl i)))
    · intro j
      have he : v (.inr j) - rt j * dot (L j) v - lp j * dot (R j) v = 0 :=
        (hj j).symm.trans (congrFun h (.inr j))
      linear_combination he
  · rintro ⟨hI, hQ⟩
    funext a
    cases a with
    | inl i => simp [hi, hI]
    | inr j =>
      rw [hj, hQ]
      change _ = (0 : K)
      ring

theorem fiberMatrices (μ : K) (O : I → (I ⊕ Q) → K) (L R : Q → (I ⊕ Q) → K)
    (left right : S → Q → K)
    (simple : ∀ t v, KerEq μ O L R (left t) (right t) v → v = 0)
    (distinct : ∀ p t : S, p ≠ t →
      ∃ v, v ≠ 0 ∧ KerEq μ O L R (left p) (right t) v) :
    ∃ (M : S → S → Matrix (I ⊕ Q) (I ⊕ Q) K)
      (h : S → Q → K) (U : S → (I ⊕ Q) → (I ⊕ Q) → K)
      (V : S → (I ⊕ Q) → Q → K),
      (∀ p t a i, M p t a (.inl i) = U t a (.inl i)) ∧
      (∀ p t a j, M p t a (.inr j) = h p j * V t a j + U t a (.inr j)) ∧
      (∀ t, (M t t).det ≠ 0) ∧ (∀ p t, p ≠ t → (M p t).det = 0) := by
  let M (p t : S) := mat μ O L R (left p) (right t)
  refine ⟨M, left, fun t a => Sum.elim (fun i => O i a - μ * unitRow (.inl i) a)
    (fun j => unitRow (.inr j) a - right t j * L j a),
    fun _ a j => -R j a, fun _ _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro p t a j
    change _ - _ - _ = _ * (-_) + (_ - _)
    ring
  · intro t
    rw [← Matrix.det_transpose]
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y he
    apply sub_eq_zero.mp
    apply simple t
    apply (mat_kernel ..).mp
    change (M t t).transpose.mulVec (x-y) = 0
    rw [Matrix.mulVec_sub, he, sub_self]
  · intro p t hpt
    obtain ⟨v, hv, hker⟩ := distinct p t hpt
    by_contra hd
    apply hv
    apply Matrix.eq_zero_of_mulVec_eq_zero (M := (M p t).transpose)
      (by rwa [Matrix.det_transpose])
    exact (mat_kernel ..).mpr hker

end LBMatrix
```

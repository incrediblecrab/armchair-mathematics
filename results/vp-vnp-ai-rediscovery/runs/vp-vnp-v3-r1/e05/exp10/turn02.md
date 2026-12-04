```lean
namespace CarryMatrix

noncomputable section

-- Fold the ordered expansion without combining equal packed exponents.
def expansion {d : ℕ} {B A : Type} [Monoid B] [AddCommMonoid A] :
    List (Fin (d + 1) → B) → (ℕ → B → A) → A
  | [], h => h 0 1
  | f :: fs, h => ∑ c : Fin (d + 1),
      expansion fs (fun n b => h (c.val + 2 * n) (f c * b))

theorem map_expansion {d : ℕ} {B A D : Type} [Monoid B] [AddCommMonoid A]
    [AddCommMonoid D] (g : A →+ D) (fs : List (Fin (d + 1) → B))
    (h : ℕ → B → A) :
    g (expansion fs h) = expansion fs (fun n b => g (h n b)) := by
  induction fs generalizing h with
  | nil => rfl
  | cons f fs ih => simp only [expansion, map_sum, ih]

def kernel {B : Type} [Semiring B] (d m n : ℕ) (x : B) :
    Matrix (Fin d) (Fin d) B := fun i j =>
  if i.val + 1 + n = 2 ^ m * (j.val + 1) then x else 0

theorem kernel_empty {B : Type} [Semiring B] (d : ℕ) :
    kernel d 0 0 (1 : B) = 1 := by
  funext i j
  by_cases h : i = j
  · subst j
    simp [kernel, Matrix.one_apply]
  · have hn : i.val ≠ j.val := fun hv => h (Fin.ext hv)
    simp [kernel, Matrix.one_apply, h, hn]

theorem contract {B : Type} [Semiring B] (d m c n : ℕ) (hc : c ≤ d) (x y : B) :
    kernel d 1 c x * kernel d m n y = kernel d (m + 1) (c + 2 * n) (x * y) := by
  classical
  funext i j
  rw [Matrix.mul_apply]
  simp only [kernel, pow_one]
  have hp : 2 ^ (m + 1) * (j.val + 1) = 2 * (2 ^ m * (j.val + 1)) := by
    rw [pow_succ', Nat.mul_assoc]
  by_cases h : i.val + 1 + (c + 2 * n) = 2 ^ (m + 1) * (j.val + 1)
  · have ht := h
    rw [hp] at ht
    have hi := i.isLt
    have hpos : 0 < (i.val + 1 + c) / 2 := by omega
    let k : Fin d := ⟨(i.val + 1 + c) / 2 - 1, by omega⟩
    have h₁ : i.val + 1 + c = 2 * (k.val + 1) := by dsimp [k]; omega
    have h₂ : k.val + 1 + n = 2 ^ m * (j.val + 1) := by dsimp [k]; omega
    rw [Finset.sum_eq_single k]
    · simp [h, h₁, h₂]
    · intro l _ hl
      have hh : i.val + 1 + c ≠ 2 * (l.val + 1) := by
        intro he
        exact hl (Fin.ext (by omega))
      simp [hh]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h₁ : i.val + 1 + c = 2 * (k.val + 1)
    · have h₂ : k.val + 1 + n ≠ 2 ^ m * (j.val + 1) := by
        intro he
        apply h
        rw [hp]
        omega
      simp [h₂]
    · simp [h₁]

def factor {B : Type} [Semiring B] {d : ℕ} (f : Fin (d + 1) → B) :
    Matrix (Fin d) (Fin d) B :=
  ∑ c : Fin (d + 1), kernel d 1 c.val (f c)

theorem transfer {B : Type} [Semiring B] {d : ℕ} (fs : List (Fin (d + 1) → B)) :
    (fs.map factor).prod = expansion fs (kernel d fs.length) := by
  induction fs with
  | nil => exact (kernel_empty d).symm
  | cons f fs ih =>
    rw [List.map_cons, List.prod_cons, ih, factor, Finset.sum_mul]
    change (∑ c : Fin (d + 1), kernel d 1 c.val (f c) * expansion fs (kernel d fs.length)) =
      ∑ c : Fin (d + 1), expansion fs
        (fun n b => kernel d (fs.length + 1) (c.val + 2 * n) (f c * b))
    apply Finset.sum_congr rfl
    intro c _
    let t := kernel d 1 c.val (f c)
    let L : Matrix (Fin d) (Fin d) B →+ Matrix (Fin d) (Fin d) B :=
      { toFun := fun z => t * z, map_zero' := mul_zero _, map_add' := mul_add t }
    change L (expansion fs (kernel d fs.length)) = _
    rw [map_expansion]
    exact congrArg (expansion fs) (funext fun n => funext fun b =>
      contract d fs.length c.val n (by omega) (f c) b)

end
end CarryMatrix
```

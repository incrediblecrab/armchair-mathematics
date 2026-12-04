```lean
namespace CarryMatrix

noncomputable section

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
    simp [kernel]
  · have hn : i.val ≠ j.val := fun hv => h (Fin.ext hv)
    simp [kernel, h, hn]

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

theorem factor_entry {B : Type} [Semiring B] {d : ℕ} (f : Fin (d + 1) → B)
    (i j : Fin d) :
    factor f i j = 0 ∨ ∃ c : Fin (d + 1), factor f i j = f c := by
  classical
  have he : factor f i j =
      ∑ c : Fin (d + 1), if i.val + 1 + c.val = 2 * (j.val + 1) then f c else 0 := by
    simp [factor, Matrix.sum_apply, kernel]
  rw [he]
  by_cases h : ∃ c : Fin (d + 1), i.val + 1 + c.val = 2 * (j.val + 1)
  · obtain ⟨c, hc⟩ := h
    right
    refine ⟨c, ?_⟩
    rw [Finset.sum_eq_single c]
    · simp [hc]
    · intro b _ hbc
      have hb : i.val + 1 + b.val ≠ 2 * (j.val + 1) := by
        intro hb
        exact hbc (Fin.ext (by omega))
      simp [hb]
    · simp
  · left
    exact Finset.sum_eq_zero fun c _ => if_neg (fun hc => h ⟨c, hc⟩)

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

def packed {B : Type} [Semiring B] {d : ℕ} :
    ℕ → List (Fin (d + 1) → B) → Polynomial B
  | _, [] => 1
  | s, f :: fs =>
    (∑ c : Fin (d + 1), Polynomial.monomial (s * c.val) (f c)) * packed (s * 2) fs

theorem packed_eq {B : Type} [Semiring B] {d : ℕ} (s : ℕ)
    (fs : List (Fin (d + 1) → B)) :
    packed s fs = expansion fs (fun n b => Polynomial.monomial (s * n) b) := by
  induction fs generalizing s with
  | nil => simp only [packed, expansion, Nat.mul_zero]; rfl
  | cons f fs ih =>
    rw [packed, ih, Finset.sum_mul, expansion]
    apply Finset.sum_congr rfl
    intro c _
    let t := Polynomial.monomial (s * c.val) (f c)
    let L : Polynomial B →+ Polynomial B :=
      { toFun := fun p => t * p, map_zero' := mul_zero _, map_add' := mul_add t }
    change L (expansion fs _) = _
    rw [map_expansion]
    apply congrArg (expansion fs)
    funext n b
    change Polynomial.monomial (s * c.val) (f c) * Polynomial.monomial (s * 2 * n) b =
      Polynomial.monomial (s * (c.val + 2 * n)) (f c * b)
    simp only [Polynomial.monomial_mul_monomial, Nat.mul_add, Nat.mul_assoc]

theorem expansion_zero {B A : Type} [Monoid B] [AddCommMonoid A] {d : ℕ}
    (fs : List (Fin (d + 1) → B)) (h : ℕ → B → A)
    (hz : ∀ n b, n + d ≤ 2 ^ fs.length * d → h n b = 0) : expansion fs h = 0 := by
  induction fs generalizing h with
  | nil => exact hz 0 1 (by simp)
  | cons f fs ih =>
    apply Finset.sum_eq_zero
    intro c _
    apply ih
    intro n b hn
    apply hz
    rw [List.length_cons, pow_succ', Nat.mul_assoc]
    have hc := c.isLt
    omega

theorem packed_coeff_zero {B : Type} [Semiring B] {d : ℕ}
    (fs : List (Fin (d + 1) → B)) (n : ℕ) (h : 2 ^ fs.length * d < n + d) :
    (packed 1 fs).coeff n = 0 := by
  let L : Polynomial B →+ B :=
    { toFun := fun p => p.coeff n
      map_zero' := by simp
      map_add' := by intro p q; simp }
  change L (packed 1 fs) = 0
  rw [packed_eq, map_expansion]
  apply expansion_zero
  intro k b hk
  have hne : k ≠ n := by omega
  change (Polynomial.monomial (1 * k) b).coeff n = 0
  simp [Polynomial.coeff_monomial, hne, Ne.symm hne]

def diagSum {B : Type} [Semiring B] (d : ℕ) : Matrix (Fin d) (Fin d) B →+ B where
  toFun M := ∑ i, M i i
  map_zero' := by simp
  map_add' M N := by simp [Finset.sum_add_distrib]

def extract {B : Type} [Semiring B] (d r : ℕ) : Polynomial B →+ B where
  toFun p := ∑ i : Fin d, p.coeff ((2 ^ r - 1) * (i.val + 1))
  map_zero' := by simp
  map_add' p q := by simp [Finset.sum_add_distrib]

theorem diag_kernel {B : Type} [Semiring B] (d r n : ℕ) (b : B) :
    diagSum d (kernel d r n b) = extract d r (Polynomial.monomial n b) := by
  change (∑ i : Fin d, kernel d r n b i i) =
    ∑ i : Fin d, (Polynomial.monomial n b).coeff ((2 ^ r - 1) * (i.val + 1))
  apply Finset.sum_congr rfl
  intro i _
  have hp : 0 < (2 : ℕ) ^ r := pow_pos (by decide) _
  have ht : (2 : ℕ) ^ r = (2 ^ r - 1) + 1 := by omega
  have he : 2 ^ r * (i.val + 1) = (2 ^ r - 1) * (i.val + 1) + (i.val + 1) := by
    calc
      _ = ((2 ^ r - 1) + 1) * (i.val + 1) := congrArg (fun z : ℕ => z * (i.val + 1)) ht
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  by_cases hn : n = (2 ^ r - 1) * (i.val + 1)
  · have hx : i.val + 1 + n = 2 ^ r * (i.val + 1) := by omega
    unfold kernel
    rw [if_pos hx, Polynomial.coeff_monomial]
    simp [hn]
  · have hx : i.val + 1 + n ≠ 2 ^ r * (i.val + 1) := by omega
    unfold kernel
    rw [if_neg hx, Polynomial.coeff_monomial]
    simp [hn, Ne.symm hn]

theorem ordered_extraction {B : Type} [Semiring B] {d : ℕ}
    (fs : List (Fin (d + 1) → B)) :
    Matrix.trace ((fs.map factor).prod) =
      ∑ i : Fin d, (packed 1 fs).coeff ((2 ^ fs.length - 1) * (i.val + 1)) := by
  change diagSum d ((fs.map factor).prod) = extract d fs.length (packed 1 fs)
  rw [transfer, packed_eq]
  simp only [map_expansion, diag_kernel, one_mul]

end
end CarryMatrix
```

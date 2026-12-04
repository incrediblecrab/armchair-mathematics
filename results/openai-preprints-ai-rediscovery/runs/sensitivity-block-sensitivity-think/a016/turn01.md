```lean
namespace TenSheets

def Cube : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Cube n

def side {n : ℕ} {α : Type} (f : Cube (n + 1) → α) (b : Bool)
    (x : Cube n) : α := f (b, x)

def total : (n : ℕ) → (Cube n → ℤ) → ℤ
  | 0, f => f ()
  | n + 1, f => total n (side f false) + total n (side f true)

def bit (b : Bool) : ℤ := if b then 1 else 0

def gap (a b : Bool) : ℤ := if a = b then 0 else 1

def degree : (n : ℕ) → (Cube n → Bool) → Cube n → ℤ
  | 0, _, _ => 0
  | n + 1, f, x =>
    degree n (side f x.1) x.2 + gap (f x) (f (!x.1, x.2))

private def mass (n : ℕ) (f : Cube n → Bool) : ℤ :=
  total n fun x => bit (f x)

private def edges : (n : ℕ) → (Cube n → Bool) → ℤ
  | 0, _ => 0
  | n + 1, f =>
    edges n (side f false) + edges n (side f true) +
      total n (fun x => gap (side f false x) (side f true x))

private theorem total_const (n : ℕ) (a : ℤ) :
    total n (fun _ => a) = 2^n * a := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total n (fun _ => a) + total n (fun _ => a) = _
    rw [ih, pow_succ]
    ring

private theorem total_add (n : ℕ) (f g : Cube n → ℤ) :
    total n (fun x => f x + g x) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun x => side f false x + side g false x) +
      total n (fun x => side f true x + side g true x) =
      (total n (side f false) + total n (side f true)) +
      (total n (side g false) + total n (side g true))
    rw [ih, ih]
    ring

private theorem total_mul (a : ℤ) (n : ℕ) (f : Cube n → ℤ) :
    total n (fun x => a * f x) = a * total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun x => a * side f false x) +
      total n (fun x => a * side f true x) = _
    rw [ih, ih]
    exact (mul_add _ _ _).symm

private theorem total_mono (n : ℕ) (f g : Cube n → ℤ) (h : ∀ x, f x ≤ g x) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    exact add_le_add
      (ih (side f false) (side g false) fun x => h (false, x))
      (ih (side f true) (side g true) fun x => h (true, x))

private theorem total_sum {J : Type} [Fintype J] (n : ℕ) (f : J → Cube n → ℤ) :
    total n (fun x => ∑ j, f j x) = ∑ j, total n (f j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun x => ∑ j, side (f j) false x) +
      total n (fun x => ∑ j, side (f j) true x) =
      ∑ j, (total n (side (f j) false) + total n (side (f j) true))
    rw [ih (fun j => side (f j) false), ih (fun j => side (f j) true),
      Finset.sum_add_distrib]

private theorem mass_bounds (n : ℕ) (f : Cube n → Bool) :
    0 ≤ mass n f ∧ mass n f ≤ 2^n := by
  constructor
  · have h := total_mono n (fun _ => 0) (fun x => bit (f x))
      (fun x => by cases f x <;> decide)
    simpa only [mass, total_const, mul_zero] using h
  · have h := total_mono n (fun x => bit (f x)) (fun _ => 1)
      (fun x => by cases f x <;> decide)
    simpa only [mass, total_const, mul_one] using h

private theorem mass_pos (n : ℕ) (f : Cube n → Bool) (h : ∃ x, f x = true) :
    0 < mass n f := by
  induction n with
  | zero =>
    obtain ⟨⟨⟩, hx⟩ := h
    change 0 < bit (f ())
    rw [hx]
    decide
  | succ n ih =>
    obtain ⟨⟨b, x⟩, hx⟩ := h
    change 0 < mass n (side f false) + mass n (side f true)
    cases b with
    | false =>
      exact add_pos_of_pos_of_nonneg (ih _ ⟨x, hx⟩) (mass_bounds n _).1
    | true =>
      exact add_pos_of_nonneg_of_pos (mass_bounds n _).1 (ih _ ⟨x, hx⟩)

private theorem edge_account (a b : ℤ) (n : ℕ) (f : Cube n → Bool) :
    total n (fun x => (if f x then a else b) * degree n f x) =
      (a + b) * edges n f := by
  induction n with
  | zero => simp [total, degree, edges]
  | succ n ih =>
    let l := side f false
    let r := side f true
    let c (z : Bool) := if z then a else b
    have cross :
        total n (fun x => c (l x) * gap (l x) (r x)) +
        total n (fun x => c (r x) * gap (r x) (l x)) =
        (a + b) * total n (fun x => gap (l x) (r x)) := by
      rw [← total_add, ← total_mul]
      apply congrArg (total n)
      funext x
      cases hl : l x <;> cases hr : r x <;> simp [c, gap, add_comm]
    change total n (fun x => c (l x) * (degree n l x + gap (l x) (r x))) +
      total n (fun x => c (r x) * (degree n r x + gap (r x) (l x))) =
      (a + b) * (edges n l + edges n r + total n (fun x => gap (l x) (r x)))
    simp only [mul_add, total_add]
    have L : total n (fun x => c (l x) * degree n l x) = (a+b)*edges n l := ih l
    have R : total n (fun x => c (r x) * degree n r x) = (a+b)*edges n r := ih r
    rw [L, R]
    linear_combination cross

-- A dyadic lower envelope for the edge boundary. Its extra slope below
-- density 1/4 lets the same induction prove the minimum-volume bound.
private def Shape (v w e : ℤ) : Prop :=
  12*w ≤ 4*e ∨ 4*w+v ≤ 4*e ∨ 2*v ≤ 4*e ∨
  4*(v-w)+v ≤ 4*e ∨ 12*(v-w) ≤ 4*e

set_option maxHeartbeats 2000000 in
private theorem edge_shape (n : ℕ) (f : Cube n → Bool) :
    Shape (2^n) (mass n f) (edges n f) := by
  induction n with
  | zero =>
    cases h : f () <;> simp [Shape, mass, edges, total, bit, h]
  | succ n ih =>
    let l := side f false
    let r := side f true
    let d := total n fun x => gap (l x) (r x)
    have lr : mass n l ≤ mass n r + d := by
      rw [← total_add (n := n) (f := fun x => bit (r x)) (g := fun x => gap (l x) (r x))]
      apply total_mono
      intro x
      cases l x <;> cases r x <;> decide
    have rl : mass n r ≤ mass n l + d := by
      rw [← total_add (n := n) (f := fun x => bit (l x)) (g := fun x => gap (l x) (r x))]
      apply total_mono
      intro x
      cases l x <;> cases r x <;> decide
    have L := ih l
    have R := ih r
    obtain ⟨l₀, l₁⟩ := mass_bounds n l
    obtain ⟨r₀, r₁⟩ := mass_bounds n r
    change Shape (2^(n+1)) (mass n l + mass n r) (edges n l + edges n r + d)
    rw [pow_succ]
    unfold Shape at L R ⊢
    rcases L with L|L|L|L|L <;> rcases R with R|R|R|R|R <;> omega

private theorem sheet_price (n : ℕ) (f : Cube n → Bool) (hne : ∃ x, f x = true)
    (cap : ∀ x, f x = true → degree n f x ≤ 2) :
    (2:ℤ)^n ≤ 4*mass n f ∧
    2*2^n ≤ total n (degree n f) + 4*mass n f := by
  have H := total_mono n
    (fun x => (if f x then (1:ℤ) else 0) * degree n f x)
    (fun x => 2 * bit (f x)) (by
      intro x
      cases h : f x with
      | false => simp [h, bit]
      | true => simpa [h, bit] using cap x h)
  rw [edge_account, total_mul] at H
  change ((1:ℤ)+0)*edges n f ≤ 2*mass n f at H
  have A := edge_account 1 1 n f
  simp only [ite_self, one_mul] at A
  have S := edge_shape n f
  have pos := mass_pos n f hne
  have hi := (mass_bounds n f).2
  unfold Shape at S
  rcases S with S|S|S|S|S <;> constructor <;> omega

/-- Ten nonempty neighboring sheets of a rejecting face cannot satisfy the
two-layer star budget at sensitivity three. At a face site with `m` active
sheets, the ten sheet sites spend `m` edges back to the face and at least
`m*(10-m)` edges towards double extensions: each unlike pair spends one,
regardless of the label on its common extension. -/
theorem ten_sheet_overload (n : ℕ) (f : Fin 10 → Cube n → Bool)
    (nonempty : ∀ j, ∃ x, f j x = true)
    (inside : ∀ j x, f j x = true → degree n (f j) x ≤ 2)
    (base : ∀ x, (∑ j, bit (f j x)) ≤ 3) :
    ∃ x, let m := ∑ j, bit (f j x)
         30 < (∑ j, degree n (f j) x) + m + m*(10-m) := by
  classical
  let V : ℤ := 2^n
  let M (x : Cube n) : ℤ := ∑ j, bit (f j x)
  let G (x : Cube n) : ℤ := ∑ j, degree n (f j) x
  let Q (x : Cube n) : ℤ := M x / 3
  have A (j) := sheet_price n (f j) (nonempty j) (inside j)
  have hM : 10*V ≤ 4*total n M := calc
    10*V = ∑ _j : Fin 10, V := by simp [nsmul_eq_mul]
    _ ≤ ∑ j, 4*mass n (f j) := Finset.sum_le_sum fun j _ => (A j).1
    _ = _ := by simp only [M, mass, total_sum, Finset.mul_sum]
  have hG : 10*(2*V) ≤ total n G + 4*total n M := calc
    10*(2*V) = ∑ _j : Fin 10, 2*V := by simp [nsmul_eq_mul]
    _ ≤ ∑ j, (total n (degree n (f j)) + 4*mass n (f j)) :=
      Finset.sum_le_sum fun j _ => (A j).2
    _ = _ := by simp only [G, M, mass, total_sum, Finset.sum_add_distrib, Finset.mul_sum]
  by_contra! bad
  have localBound (x : Cube n) : G x + 9*M x + (-3)*Q x ≤ 30 := by
    have h : G x + M x + M x*(10-M x) ≤ 30 := bad x
    have hi : M x ≤ 3 := base x
    have lo : 0 ≤ M x := Finset.sum_nonneg fun j _ => by cases f j x <;> decide
    have casesM : M x = 0 ∨ M x = 1 ∨ M x = 2 ∨ M x = 3 := by omega
    rcases casesM with e|e|e|e <;> norm_num [Q, e] at h ⊢ <;> omega
  have U := total_mono n _ _ localBound
  simp only [total_add, total_mul, total_const] at U
  change total n G + 9*total n M + (-3)*total n Q ≤ V*30 at U
  have remBound (x : Cube n) : 3*Q x ≤ M x := by dsimp [Q]; omega
  have D := total_mono n _ _ remBound
  rw [total_mul] at D
  have impossible : 3 ∣ 10*V := ⟨4*total n Q, by omega⟩
  have mod_pow (k : ℕ) : (2:ℤ)^k % 3 ≠ 0 := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  obtain ⟨z, hz⟩ := impossible
  have nz : V % 3 ≠ 0 := mod_pow n
  omega

end TenSheets
```

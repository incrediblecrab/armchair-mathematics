```lean
namespace LNDOrbit

open scoped Polynomial

variable {k A K : Type*} [Field k] [CommRing A] [Algebra k A] [Field K] [CharZero K]
variable (D : Derivation k A A) (nil : ∀ x : A, ∃ n : ℕ, D^[n] x = 0)
variable (f : A →+* K)

private theorem iter_zero (n : ℕ) : D^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private theorem killed_late {x : A} {m n : ℕ} (hm : D^[m] x = 0) (hle : m ≤ n) :
    D^[n] x = 0 := by
  rw [show n = (n-m)+m by omega, Function.iterate_add_apply, hm, iter_zero]

noncomputable def orbit (x : A) : K[X] := by
  classical
  exact ∑ j ∈ Finset.range (Nat.find (nil x)),
    Polynomial.monomial j (f (D^[j] x) / (j.factorial : K))

theorem orbit_coeff (x : A) (n : ℕ) :
    (orbit D nil f x).coeff n = f (D^[n] x) / (n.factorial : K) := by
  classical
  change Polynomial.lcoeff K n (∑ j ∈ Finset.range (Nat.find (nil x)),
    Polynomial.monomial j (f (D^[j] x) / (j.factorial : K))) = _
  rw [map_sum]
  change (∑ j ∈ Finset.range (Nat.find (nil x)),
    (Polynomial.monomial j (f (D^[j] x) / (j.factorial : K))).coeff n) = _
  rw [Finset.sum_eq_single n]
  · simp [Polynomial.coeff_monomial]
  · intro j _ hj
    simp [Polynomial.coeff_monomial, Ne.symm hj]
  · intro hn
    have hl : Nat.find (nil x) ≤ n := by simpa using hn
    rw [killed_late D (Nat.find_spec (nil x)) hl, map_zero, zero_div]
    simp

theorem orbit_initial (x : A) : (orbit D nil f x).coeff 0 = f x := by
  rw [orbit_coeff]
  simp

theorem orbit_derivative (x : A) :
    (orbit D nil f x).derivative = orbit D nil f (D x) := by
  ext n
  rw [Polynomial.coeff_derivative, orbit_coeff, orbit_coeff, Function.iterate_succ_apply,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h₁ : (n : K) + 1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have h₂ : (n.factorial : K) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

private theorem eq_of_initial_derivative (p q : K[X])
    (h₀ : p.coeff 0 = q.coeff 0) (hd : p.derivative = q.derivative) : p = q := by
  have h : (p-q).derivative = 0 := by rw [Polynomial.derivative_sub, hd, sub_self]
  have he := Polynomial.eq_C_of_derivative_eq_zero h
  rw [Polynomial.coeff_sub, h₀, sub_self, map_zero] at he
  exact sub_eq_zero.mp he

theorem orbit_zero : orbit D nil f 0 = 0 := by
  ext n
  rw [orbit_coeff, iter_zero, map_zero, zero_div, Polynomial.coeff_zero]

theorem orbit_add (x y : A) :
    orbit D nil f (x+y) = orbit D nil f x + orbit D nil f y := by
  have hi (n : ℕ) : D^[n] (x+y) = D^[n] x + D^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
  ext n
  rw [Polynomial.coeff_add, orbit_coeff, orbit_coeff, orbit_coeff, hi, map_add, add_div]

theorem orbit_mul (x y : A) :
    orbit D nil f (x*y) = orbit D nil f x * orbit D nil f y := by
  obtain ⟨m, hm⟩ := nil x
  obtain ⟨n, hn⟩ := nil y
  suffices H : ∀ l m n : ℕ, ∀ x y : A, m+n=l → D^[m] x = 0 → D^[n] y = 0 →
      orbit D nil f (x*y) = orbit D nil f x * orbit D nil f y from
    H _ m n x y rfl hm hn
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro m n x y he hx hy
    cases m with
    | zero =>
      have hz : x = 0 := hx
      simp only [hz, zero_mul, orbit_zero]
    | succ m =>
      cases n with
      | zero =>
        have hz : y = 0 := hy
        simp only [hz, mul_zero, orbit_zero]
      | succ n =>
        have hx' : D^[m] (D x) = 0 := (Function.iterate_succ_apply D m x) ▸ hx
        have hy' : D^[n] (D y) = 0 := (Function.iterate_succ_apply D n y) ▸ hy
        have h₁ := ih (m + (n+1)) (by omega) m (n+1) (D x) y rfl hx' hy
        have h₂ := ih ((m+1) + n) (by omega) (m+1) n x (D y) rfl hx hy'
        apply eq_of_initial_derivative
        · have mul0 (p q : K[X]) : (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
            simp [Polynomial.coeff_mul]
          rw [mul0, orbit_initial, orbit_initial, orbit_initial, map_mul]
        · rw [orbit_derivative, D.leibniz]
          change orbit D nil f (x * D y + y * D x) = _
          rw [orbit_add, mul_comm y (D x), h₁, h₂, Polynomial.derivative_mul,
            orbit_derivative, orbit_derivative] <;> ring

noncomputable def curve : A →+* K[X] where
  toFun := orbit D nil f
  map_zero' := orbit_zero D nil f
  map_add' := orbit_add D nil f
  map_mul' := orbit_mul D nil f
  map_one' := by
    apply eq_of_initial_derivative
    · simp [orbit_initial]
    · rw [orbit_derivative, D.map_one_eq_zero, orbit_zero, Polynomial.derivative_one]

theorem exists_polynomial_orbit :
    ∃ E : A →+* K[X], (∀ x, (E x).coeff 0 = f x) ∧
      (∀ x, (E x).derivative = E (D x)) :=
  ⟨curve D nil f, orbit_initial D nil f, orbit_derivative D nil f⟩

theorem detected_motion {x : A} (hx : f (D x) ≠ 0) :
    0 < (curve D nil f x).natDegree := by
  by_contra! h
  have he := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  have hd : (curve D nil f x).derivative = 0 := by
    conv_lhs => rw [he]
    exact Polynomial.derivative_C _
  change (orbit D nil f x).derivative = 0 at hd
  rw [orbit_derivative] at hd
  apply hx
  rw [← orbit_initial D nil f (D x), hd, Polynomial.coeff_zero]

end LNDOrbit
```

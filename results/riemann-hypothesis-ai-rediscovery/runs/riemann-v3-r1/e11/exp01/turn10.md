```lean
namespace Fold16Poly

def seed : List ℤ :=
  [994242, 5880818, 16181103, 27929215, 34292965, 32140981, 24063521,
   14857737, 7746783, 3473906, 1359524, 469907, 144882, 40184, 10099,
   2314, 486, 94, 17, 3]

noncomputable def val : List ℤ → ℂ → ℂ
  | [], _ => 0
  | a :: p, z => (a : ℂ) + z * val p z

def mass : List ℤ → ℕ
  | [] => 0
  | a :: p => a.natAbs + mass p

def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a+b) :: plus p q

def times : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => plus (q.map (fun b => a*b)) (0 :: times p q)

def splitCoeffs : List ℤ → List ℤ × List ℤ
  | [] => ([], [])
  | a :: p => (a :: (splitCoeffs p).2, (splitCoeffs p).1)

def step (p : List ℤ) : List ℤ :=
  let (e, o) := splitCoeffs p
  plus (times e e) (0 :: (times o o).map (fun b => (-1)*b))

theorem val_plus (p q : List ℤ) (z : ℂ) :
    val (plus p q) z = val p z + val q z := by
  induction p generalizing q with
  | nil => simp [plus, val]
  | cons a p ih =>
    cases q with
    | nil => simp [plus, val]
    | cons b q =>
      simp only [plus, val, Int.cast_add, ih]
      ring

theorem val_scale (a : ℤ) (p : List ℤ) (z : ℂ) :
    val (p.map (fun b => a*b)) z = (a : ℂ) * val p z := by
  induction p with
  | nil => simp [val]
  | cons b p ih =>
    simp only [List.map_cons, val, Int.cast_mul, ih]
    ring

theorem val_times (p q : List ℤ) (z : ℂ) :
    val (times p q) z = val p z * val q z := by
  induction p with
  | nil => simp [val, times]
  | cons a p ih =>
    rw [times, val_plus, val_scale]
    simp only [val, Int.cast_zero, zero_add, ih]
    ring

theorem val_split (p : List ℤ) (z : ℂ) :
    val p z = val (splitCoeffs p).1 (z^2) + z * val (splitCoeffs p).2 (z^2) := by
  induction p with
  | nil => simp [splitCoeffs, val]
  | cons a p ih =>
    change (a : ℂ) + z * val p z =
      ((a : ℂ) + z^2 * val (splitCoeffs p).2 (z^2)) + z * val (splitCoeffs p).1 (z^2)
    rw [ih]
    ring

theorem val_step (p : List ℤ) (z : ℂ) :
    val (step p) (z^2) = val p z * val p (-z) := by
  change val (plus (times (splitCoeffs p).1 (splitCoeffs p).1)
    (0 :: (times (splitCoeffs p).2 (splitCoeffs p).2).map (fun b => (-1)*b))) (z^2) = _
  rw [val_plus, val, val_scale, val_times, val_times, val_split p z, val_split p (-z),
    show (-z)^2 = z^2 by ring]
  push_cast
  ring

theorem val_bound (p : List ℤ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖val p z‖ ≤ (mass p : ℝ) := by
  induction p with
  | nil => simp [mass, val]
  | cons a p ih =>
    have h : ‖(a : ℂ)‖ = (a.natAbs : ℝ) := by
      simp [Int.cast_natAbs, Real.norm_eq_abs]
    calc
      ‖val (a :: p) z‖ ≤ ‖(a : ℂ)‖ + ‖z * val p z‖ := norm_add_le _ _
      _ ≤ (a.natAbs : ℝ) + (mass p : ℝ) := by
        rw [h, norm_mul]
        exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) hz).trans ih)
      _ = _ := by simp [mass]

def D : ℕ := 10^6

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem three_steps :
    let p := step seed
    let q := step p
    let r := step q
    mass seed ≤ 170*D ∧ mass p ≤ 6*D^2 ∧ mass q ≤ 5*D^4 ∧
      5 * mass (plus r [0, (7 : ℤ)*(D : ℤ)^8]) ≤ 6*D^8 := by
  decide +kernel

noncomputable def normalized (p : List ℤ) (d : ℕ) (z : ℂ) : ℂ :=
  val p z / (d : ℂ)

theorem normalized_step (p : List ℤ) (d : ℕ) (z : ℂ) :
    normalized (step p) (d^2) (z^2) = normalized p d z * normalized p d (-z) := by
  simp only [normalized, val_step, Nat.cast_pow, div_mul_div_comm, pow_two]

theorem normalized_bound (p : List ℤ) {d A : ℕ} (hd : 0 < d)
    (h : mass p ≤ A*d) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖normalized p d z‖ ≤ (A : ℝ) := by
  rw [normalized, norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hd)]
  exact (val_bound p hz).trans (by exact_mod_cast h)

theorem normalized_third_linear {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖normalized (step (step (step seed))) (D^8) z + 7*z‖ ≤ 6/5 := by
  let r := step (step (step seed))
  have hd : (D : ℂ)^8 ≠ 0 := by norm_num [D]
  have hid : normalized r (D^8) z + 7*z =
      val (plus r [0, (7 : ℤ)*(D : ℤ)^8]) z / (D^8 : ℕ) := by
    simp only [normalized, val_plus, val, Int.cast_zero, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Nat.cast_pow, mul_zero, add_zero, zero_add]
    push_cast
    field_simp [hd] <;> ring
  change ‖normalized r (D^8) z + 7*z‖ ≤ 6/5
  rw [hid, norm_div, Complex.norm_natCast, div_le_iff₀ (by norm_num [D])]
  have h : 5 * (mass (plus r [0, (7 : ℤ)*(D : ℤ)^8]) : ℝ) ≤
      6 * ((D^8 : ℕ) : ℝ) := by exact_mod_cast three_steps.2.2.2
  linarith only [h, val_bound (plus r [0, (7 : ℤ)*(D : ℤ)^8]) hz]

end Fold16Poly
```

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
      cases a with
      | ofNat n => exact Complex.norm_natCast n
      | negSucc n =>
        change ‖((Int.negSucc n : ℤ) : ℂ)‖ = ((n+1 : ℕ) : ℝ)
        rw [show ((Int.negSucc n : ℤ) : ℂ) = -((n+1 : ℕ) : ℂ) by simp [Int.negSucc_eq],
          norm_neg, Complex.norm_natCast]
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
  unfold normalized
  rw [val_step, Nat.cast_pow, div_mul_div_comm, pow_two (d : ℂ)]

theorem normalized_bound (p : List ℤ) {d A : ℕ} (hd : 0 < d)
    (h : mass p ≤ A*d) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖normalized p d z‖ ≤ (A : ℝ) := by
  rw [normalized, norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hd)]
  exact (val_bound p hz).trans (by exact_mod_cast h)

theorem normalized_third_linear {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖normalized (step (step (step seed))) (D^8) z + 7*z‖ ≤ 6/5 := by
  let r := step (step (step seed))
  have hn : ((D^8 : ℕ) : ℂ) ≠ 0 := by norm_num [D]
  have hcast : (((7 : ℤ)*(D : ℤ)^8 : ℤ) : ℂ) = 7 * ((D^8 : ℕ) : ℂ) := by
    norm_num [D]
  have hid : normalized r (D^8) z + 7*z =
      val (plus r [0, (7 : ℤ)*(D : ℤ)^8]) z / ((D^8 : ℕ) : ℂ) := by
    rw [normalized, val_plus]
    simp only [val, Int.cast_zero, hcast, zero_add, mul_zero, add_zero]
    apply (eq_div_iff hn).2
    rw [add_mul, div_mul_cancel₀ _ hn]
    ring
  change ‖normalized r (D^8) z + 7*z‖ ≤ 6/5
  rw [hid, norm_div, Complex.norm_natCast, div_le_iff₀ (by norm_num [D])]
  have h : 5 * (mass (plus r [0, (7 : ℤ)*(D : ℤ)^8]) : ℝ) ≤
      6 * ((D^8 : ℕ) : ℝ) := by exact_mod_cast three_steps.2.2.2
  linarith only [h, val_bound (plus r [0, (7 : ℤ)*(D : ℤ)^8]) hz]

theorem step_error {F G : ℂ → ℂ}
    (hG : ∀ w : ℂ, G (w^2) = F w * F (-w))
    {p : List ℤ} {d A : ℕ} (hd : 0 < d) (hm : mass p ≤ A*d) {e : ℝ}
    (herr : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖F w - normalized p d w‖ ≤ e)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖G z - normalized (step p) (d^2) z‖ ≤ e*(2*(A : ℝ)+e) := by
  obtain ⟨w, rfl⟩ : ∃ w : ℂ, w^2 = z := by
    by_cases h : z = 0
    · exact ⟨0, by simp [h]⟩
    · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
      rw [pow_two, ← Complex.exp_add,
        show Complex.log z / 2 + Complex.log z / 2 = Complex.log z by ring, Complex.exp_log h]
  rw [norm_pow] at hz
  have hw : ‖w‖ ≤ 1 := by nlinarith only [hz, sq_nonneg (‖w‖ - 1)]
  have hn : ‖-w‖ ≤ 1 := by simpa using hw
  let V := normalized p d
  have b₁ : ‖V w‖ ≤ A := normalized_bound p hd hm hw
  have b₂ : ‖V (-w)‖ ≤ A := normalized_bound p hd hm hn
  have he : 0 ≤ e := (norm_nonneg _).trans (herr w hw)
  have bf : ‖F (-w)‖ ≤ e + A := calc
    _ = ‖(F (-w)-V (-w)) + V (-w)‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (herr _ hn) b₂)
  rw [hG, normalized_step]
  change ‖F w * F (-w) - V w * V (-w)‖ ≤ _
  calc
    _ = ‖(F w - V w)*F (-w) + V w*(F (-w) - V (-w))‖ := by congr 1; ring
    _ ≤ ‖(F w - V w)*F (-w)‖ + ‖V w*(F (-w) - V (-w))‖ := norm_add_le _ _
    _ ≤ e*(e+A) + A*e := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul (herr _ hw) bf (norm_nonneg _) he)
        (mul_le_mul b₁ (herr _ hn) (norm_nonneg _) (Nat.cast_nonneg _))
    _ = _ := by ring

private theorem triangle_via (x y b : ℂ) : ‖x+b‖ ≤ ‖x-y‖ + ‖y+b‖ := by
  calc
    ‖x+b‖ = ‖(x-y)+(y+b)‖ := congrArg norm (by abel)
    _ ≤ _ := norm_add_le _ _

set_option maxHeartbeats 1800000 in
theorem third_dominance_of_seed_error {F G H J : ℂ → ℂ}
    (hG : ∀ w : ℂ, G (w^2) = F w * F (-w))
    (hH : ∀ w : ℂ, H (w^2) = G w * G (-w))
    (hJ : ∀ w : ℂ, J (w^2) = H w * H (-w))
    (herr : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖F w - normalized seed D w‖ ≤ 1/200000)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖J z + 7*z‖ ≤ 7/4 := by
  have hd : 0 < D := by decide
  have b₁ (w : ℂ) (hw : ‖w‖ ≤ 1) :
      ‖G w - normalized (step seed) (D^2) w‖ ≤ 1/500 :=
    (step_error hG hd three_steps.1 herr w hw).trans (by norm_num)
  have b₂ (w : ℂ) (hw : ‖w‖ ≤ 1) :
      ‖H w - normalized (step (step seed)) (D^4) w‖ ≤ 1/40 := by
    have h := step_error hH (pow_pos hd 2) three_steps.2.1 b₁ w hw
    rw [← pow_mul] at h
    exact h.trans (by norm_num)
  let V := normalized (step (step (step seed))) (D^8)
  have b₃ : ‖J z - V z‖ ≤ 1/2 := by
    have h := step_error hJ (pow_pos hd 4) three_steps.2.2.1 b₂ z hz
    rw [← pow_mul] at h
    exact h.trans (by norm_num)
  exact (triangle_via (J z) (V z) (7*z)).trans
    ((add_le_add b₃ (normalized_third_linear hz)).trans (by norm_num))

theorem val_real_nonneg (p : List ℤ) (hp : ∀ a ∈ p, 0 ≤ a)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (val p (x : ℂ)).re := by
  induction p with
  | nil => simp [val]
  | cons a p ih =>
    have ha : 0 ≤ (a : ℝ) := by exact_mod_cast hp a (by simp)
    have ht := ih (fun b hb => hp b (List.mem_cons_of_mem _ hb))
    simpa [val, Complex.add_re, Complex.mul_re] using add_nonneg ha (mul_nonneg hx ht)

theorem seed_real_lower {x : ℝ} (hx : 0 ≤ x) :
    1/2 ≤ ‖normalized seed D (x : ℂ)‖ := by
  have ht := val_real_nonneg seed.tail (by decide) hx
  have h : (994242 : ℝ) ≤ (val seed (x : ℂ)).re := by
    change (994242 : ℝ) ≤ ((994242 : ℂ) + (x : ℂ) * val seed.tail (x : ℂ)).re
    simpa [Complex.add_re, Complex.mul_re] using
      (show (994242 : ℝ) ≤ 994242 + x * (val seed.tail (x : ℂ)).re by
        linarith only [mul_nonneg hx ht])
  rw [normalized, norm_div, Complex.norm_natCast, le_div_iff₀ (by norm_num [D])]
  exact (by norm_num [D] : 1/2 * (D : ℝ) ≤ 994242).trans (h.trans (Complex.re_le_norm _))

end Fold16Poly
```

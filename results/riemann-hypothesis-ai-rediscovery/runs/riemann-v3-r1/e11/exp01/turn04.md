```lean
def fold16Seed : List ℤ :=
  [994242, 5880818, 16181103, 27929215, 34292965, 32140981, 24063521,
   14857737, 7746783, 3473906, 1359524, 469907, 144882, 40184, 10099,
   2314, 486, 94, 17, 3]

def fold16Graeffe (v : List ℤ) : List ℤ :=
  (List.range v.length).map fun k =>
    ((List.range (2*k+1)).map fun i =>
      let p := v.getD i 0 * v.getD (2*k-i) 0
      if i % 2 = 0 then p else -p).sum

def fold16Mass (v : List ℤ) : ℤ := ((v.map Int.natAbs).sum : ℕ)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem fold16_arithmetic_certificate :
    let D : ℤ := 10^6
    let u := fold16Graeffe fold16Seed
    let v := fold16Graeffe u
    let w := fold16Graeffe v
    fold16Mass fold16Seed ≤ 170*D ∧
    fold16Mass u ≤ 6*D^2 ∧
    fold16Mass v ≤ 5*D^4 ∧
    v.getD 1 0 < 0 ∧
    138*D^4 < 100*(-2*v.getD 1 0 - fold16Mass v) ∧
    w.getD 1 0 < 0 ∧
    4*(fold16Mass w + w.getD 1 0) + 2*D^8 < -w.getD 1 0 := by
  decide +kernel

theorem fold16_product_error {a b p q : ℂ} {e A : ℝ}
    (ha : ‖a-p‖ ≤ e) (hb : ‖b-q‖ ≤ e) (hp : ‖p‖ ≤ A) (hq : ‖q‖ ≤ A) :
    ‖a*b - p*q‖ ≤ e*(2*A+e) := by
  have he := (norm_nonneg _).trans ha
  have hA := (norm_nonneg _).trans hp
  have hb' : ‖b‖ ≤ e+A := calc
    ‖b‖ = ‖(b-q)+q‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hb hq)
  calc
    ‖a*b-p*q‖ = ‖(a-p)*b + p*(b-q)‖ := by congr 1; ring
    _ ≤ ‖(a-p)*b‖ + ‖p*(b-q)‖ := norm_add_le _ _
    _ ≤ e*(e+A) + A*e := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul ha hb' (norm_nonneg _) he)
        (mul_le_mul hp hb (norm_nonneg _) hA)
    _ = _ := by ring

theorem fold16_error_mono {e E A : ℝ} (he : 0 ≤ e) (h : e ≤ E) (hA : 0 ≤ A) :
    e*(2*A+e) ≤ E*(2*A+E) :=
  mul_le_mul h (by linarith) (by linarith) (he.trans h)

theorem fold16_round_errors {e : ℝ} (he : 0 ≤ e) (h : e ≤ 1/200000) :
    let d := e*(2*170+e)
    let f := d*(2*6+d)
    f < 1/40 ∧ f*(2*5+f) < 1/2 := by
  let d := e*(2*170+e)
  let f := d*(2*6+d)
  change f < 1/40 ∧ f*(2*5+f) < 1/2
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hf0 : 0 ≤ f := by dsimp [f]; positivity
  have hd : d ≤ 1/500 :=
    (fold16_error_mono he h (A := 170) (by norm_num)).trans (by norm_num)
  have hf : f < 1/40 :=
    (fold16_error_mono hd0 hd (A := 6) (by norm_num)).trans_lt (by norm_num)
  exact ⟨hf, (fold16_error_mono hf0 hf.le (A := 5) (by norm_num)).trans_lt (by norm_num)⟩
```

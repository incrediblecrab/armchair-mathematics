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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem fold16_arithmetic_certificate :
    let D : ℤ := 10^6
    let u := fold16Graeffe fold16Seed
    let v := fold16Graeffe u
    fold16Mass fold16Seed ≤ 170*D ∧
    fold16Mass u ≤ 6*D^2 ∧
    v.getD 1 0 < 0 ∧
    138*D^4 < 100*(-2*v.getD 1 0 - fold16Mass v) := by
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

theorem fold16_two_round_error {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/200000) :
    let d := e*(2*170+e)
    d*(2*6+d) < 1/40 := by
  let d := e*(2*170+e)
  change d*(2*6+d) < 1/40
  have hd : d ≤ 1/500 := calc
    d ≤ (1/200000 : ℝ)*(2*170+1/200000) :=
      mul_le_mul he' (add_le_add_left he' _) (by linarith) (by norm_num)
    _ ≤ _ := by norm_num
  have h0 : 0 ≤ d := by dsimp [d]; positivity
  calc
    d*(2*6+d) ≤ (1/500 : ℝ)*(2*6+1/500) :=
      mul_le_mul hd (add_le_add_left hd _) (by linarith) (by norm_num)
    _ < _ := by norm_num
```

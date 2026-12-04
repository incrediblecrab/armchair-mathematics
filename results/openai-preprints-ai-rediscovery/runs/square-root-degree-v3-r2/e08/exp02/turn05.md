```lean
namespace TernaryGateCert

abbrev Cell := Fin 12
abbrev Col := Fin 6 × Fin 6

def pm : Cell → ℕ × ℕ :=
  ![(0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(4,0),(4,1),(5,0)]

def wt : Cell → ℤ := ![32,160,160,160,240,60,80,80,20,20,10,2]

def obj (q : Cell) : ℤ :=
  2 * wt q * (((pm q).1 : ℤ) - ((pm q).2 : ℤ))

def phi (a : Col) (q : Cell) : ℤ :=
  let i := a.1.val
  let j := a.2.val
  let p := (pm q).1
  let m := (pm q).2
  if i+j ≤ p+m then
    ((p+m-i).choose j : ℤ) * ∑ l ∈ Finset.range (i+1),
      (-1 : ℤ)^l * (m.choose l : ℤ) * (p.choose (i-l) : ℤ)
  else 0

def oddCol (a : Col) (q : Cell) : ℤ :=
  if a.1.val % 2 = 1 then phi a q else 0

def evenCol (a : Col) (q : Cell) : ℤ :=
  if a.1.val % 2 = 1 then 0 else phi a q

def allowed (g : Fin 5) (k : Fin 19) (a : Col) : Bool :=
  let i := a.1.val
  let j := a.2.val
  let invhi := if g.val = 4 then 0 else 12 / (g.val+1)
  decide (0 < i+j ∧ i+j ≤ 5 ∧ (k.val = 18 ∨
    (if i%2 = 1 then 6*i+3*g.val*j else 6*j+invhi*i) ≤ k.val+6))

def pick (g : Fin 5) (k : Fin 19) : Fin 9 :=
  if k.val = 18 then 4 else
  match g.val with
  | 0 => if k.val < 12 then 1 else if k.val < 17 then 6 else 4
  | 1 => if k.val < 3 then 0 else if k.val < 6 then 1 else
         if k.val < 12 then 5 else if k.val < 17 then 8 else 4
  | 2 => if k.val < 6 then 0 else if k.val < 12 then 3 else 2
  | 3 => if k.val < 9 then 0 else if k.val < 12 then 3 else 2
  | _ => if k.val < 12 then 0 else 7

def den : Fin 9 → ℤ := ![1,1,11,1,1,7,4,45,9]
def u : Fin 9 → ℤ := ![0,2,20,2,2,14,11,128,15]

def aa : Fin 9 → Cell → ℤ :=
  ![![0,0,0,0,0,0,0,0,0,0,0,1024],
    ![0,320,0,640,0,0,640,0,0,320,0,64],
    ![0,5120,0,5120,7680,0,5120,2560,640,2560,640,0],
    ![0,2560,0,0,0,0,0,0,320,0,160,352],
    ![0,320,320,640,480,120,480,320,40,160,60,20],
    ![0,4480,0,0,0,0,8960,0,2560,0,640,0],
    ![0,1280,0,2560,1920,0,1920,1280,0,640,320,64],
    ![0,40960,0,0,61440,0,20480,0,5120,12800,2560,512],
    ![0,2880,0,5760,5760,0,3840,1920,0,1920,960,0]]

def bb : Fin 9 → Cell → ℤ :=
  ![![0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,-320,0,-640,0,0,-640,0,0,-320,0,-64],
    ![0,-5120,0,-5120,-7680,0,2560,-2560,-640,-2560,320,320],
    ![0,-2560,0,0,0,0,0,0,-320,0,-160,-32],
    ![0,-320,-320,-320,-480,-120,-160,-160,-40,-40,-20,-4],
    ![0,-4480,0,0,0,0,-8960,0,-2560,0,-640,2304],
    ![0,-2560,0,-2560,-1920,0,-1920,-1280,128,-640,-320,-64],
    ![0,-40960,0,0,-61440,0,-20480,0,-5120,0,-2560,-512],
    ![0,-2880,0,-5120,-5760,0,2560,-1920,320,-1920,-960,576]]

def ra (d : Fin 9) (q : Cell) := aa d q - den d * obj q
def rb (d : Fin 9) (q : Cell) := bb d q + u d * wt q
def reward (d : Fin 9) (q : Cell) := max 0 (|aa d q| + bb d q)
def boundNum (d : Fin 9) := (∑ q, reward d q) + 512 * u d

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem finite_check : ∀ (g : Fin 5) (k : Fin 19),
    let d := pick g k
    0 < den d ∧ 6 * boundNum d ^ 2 ≤ ((k.val : ℤ)+6) * (1024 * den d)^2 ∧
      ∀ a : Col, allowed g k a = true →
        (∑ q, ra d q * oddCol a q + rb d q * evenCol a q) = 0 := by
  decide

theorem profile_bound (g : Fin 5) (k : Fin 19) (h : Col → ℝ) (t v : Cell → ℝ)
    (supp : ∀ a, allowed g k a ≠ true → h a = 0)
    (ht : ∀ q, t q = ∑ a, h a * (oddCol a q : ℝ))
    (hv : ∀ q, v q = ∑ a, h a * (evenCol a q : ℝ))
    (box : ∀ q, |t q| ≤ v q ∧ v q ≤ 1)
    (hm : ∑ q, (wt q : ℝ) * v q = 512)
    (L : ℝ) (hL : ∑ q, (obj q : ℝ) * t q = 1024 * L) :
    L ≤ Real.sqrt (((k.val : ℝ)+6)/6) := by
  let d := pick g k
  obtain ⟨hd,hsq,hcols⟩ := finite_check g k
  have hd' : 0 < (den d : ℝ) := by exact_mod_cast hd
  have hsq' : 6 * (boundNum d : ℝ)^2 ≤ ((k.val : ℝ)+6) * (1024 * (den d : ℝ))^2 := by
    exact_mod_cast hsq
  have hzcol (a : Col) (ha : allowed g k a = true) :
      (∑ q, (ra d q : ℝ) * (oddCol a q : ℝ) + (rb d q : ℝ) * (evenCol a q : ℝ)) = 0 := by
    exact_mod_cast hcols a ha
  have hz : (∑ q, (ra d q : ℝ)*t q + (rb d q : ℝ)*v q) = 0 := calc
    _ = ∑ q, ∑ a, h a * ((ra d q : ℝ) * (oddCol a q : ℝ) +
        (rb d q : ℝ) * (evenCol a q : ℝ)) := by
          apply Finset.sum_congr rfl
          intro q _
          rw [ht q, hv q, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro a _
          ring
    _ = ∑ a, ∑ q, h a * ((ra d q : ℝ) * (oddCol a q : ℝ) +
        (rb d q : ℝ) * (evenCol a q : ℝ)) := Finset.sum_comm
    _ = 0 := by
          apply Finset.sum_eq_zero
          intro a _
          rw [← Finset.mul_sum]
          by_cases ha : allowed g k a = true
          · rw [hzcol a ha, mul_zero]
          · rw [supp a ha, zero_mul]
  have he : (∑ q, (ra d q : ℝ)*t q + (rb d q : ℝ)*v q) =
      (∑ q, (aa d q : ℝ)*t q + (bb d q : ℝ)*v q) -
      (den d : ℝ)*(∑ q, (obj q : ℝ)*t q) + (u d : ℝ)*(∑ q, (wt q : ℝ)*v q) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    simp only [ra, rb, Int.cast_sub, Int.cast_add, Int.cast_mul]
    ring
  rw [he, hm, hL] at hz
  have per (q : Cell) : (aa d q : ℝ)*t q + (bb d q : ℝ)*v q ≤ (reward d q : ℝ) := by
    have e : (aa d q : ℝ)*t q ≤ |(aa d q : ℝ)|*v q := calc
      _ ≤ |(aa d q : ℝ)*t q| := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (box q).1 (abs_nonneg _)
    have h₁ : 0 ≤ (reward d q : ℝ) := by
      exact_mod_cast (le_max_left 0 (|aa d q| + bb d q))
    have h₂ : |(aa d q : ℝ)| + (bb d q : ℝ) ≤ (reward d q : ℝ) := by
      exact_mod_cast (le_max_right 0 (|aa d q| + bb d q))
    calc
      _ ≤ (|(aa d q : ℝ)| + (bb d q : ℝ))*v q := by linarith only [e]
      _ ≤ (reward d q : ℝ)*v q :=
        mul_le_mul_of_nonneg_right h₂ ((abs_nonneg _).trans (box q).1)
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (box q).2 h₁
  have total := Finset.sum_le_sum (s := Finset.univ) (fun q _ => per q)
  have hu : 1024*(den d : ℝ)*L ≤ (boundNum d : ℝ) := by
    unfold boundNum
    push_cast
    linarith only [hz, total]
  by_contra! hbad
  have hx : 0 ≤ (((k.val : ℝ)+6)/6) := by positivity
  have hlt : (1024*(den d : ℝ))*Real.sqrt (((k.val : ℝ)+6)/6) < (boundNum d : ℝ) :=
    (mul_lt_mul_of_pos_left hbad (show 0 < 1024*(den d : ℝ) by positivity)).trans_le hu
  have hh := mul_self_lt_mul_self (show 0 ≤
    (1024*(den d : ℝ))*Real.sqrt (((k.val : ℝ)+6)/6) by positivity) hlt
  have eid : 6 * ((1024*(den d : ℝ))*Real.sqrt (((k.val : ℝ)+6)/6))^2 =
      ((k.val : ℝ)+6)*(1024*(den d : ℝ))^2 := by
    rw [mul_pow, Real.sq_sqrt hx]
    ring
  nlinarith only [hh, hsq', eid]

end TernaryGateCert
```

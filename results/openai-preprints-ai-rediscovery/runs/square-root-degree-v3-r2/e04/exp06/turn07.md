```lean
namespace TenWeight

set_option maxRecDepth 80000
set_option maxHeartbeats 0

abbrev Cell := Fin 48
def b (c : Cell) := c.val / 24
def j (c : Cell) := c.val / 4 % 6
def l (c : Cell) := c.val % 4
def a (k : Cell) := (1 + b k + j k + l k) % 2

def cost (k : Cell) := 36*a k + 25*b k + 9*j k + 16*l k
def mass (c : Cell) : ℤ := 2 * (Nat.choose 5 (j c) : ℤ) * (Nat.choose 3 (l c) : ℤ)
def lin (c : Cell) : ℤ := 38 - 10*(b c : ℤ) - 6*(j c : ℤ) - 8*(l c : ℤ)
def phi (k c : Cell) : ℤ :=
  (-1 : ℤ)^(b k * b c) * repairK 5 (j k) (j c) * repairK 3 (l k) (l c)

structure Cert where
  lo : ℕ
  hi : ℕ
  q : ℕ
  bits : ℕ

def cert : Fin 12 → Cert
  | 0 => ⟨0, 8, 1, 0x5000000000000000000000000000000000000000300000406⟩
  | 1 => ⟨9, 15, 1, 0x5000000fd00000000000000fd000000000000000000000406⟩
  | 2 => ⟨16, 24, 1, 0x5000100010000000000ff00fffe00fe0000fd0000fc000006⟩
  | 3 => ⟨25, 33, 6, 0x9000d0000040006fd00fd0000f600f4f100ed0000e80000000e00120600080000000000fa00f80000f20000ee000024⟩
  | 4 => ⟨34, 35, 1, 0x2000200000100010100010000ff00fffe00fe0000fb00000001000102000200000000000000000000fd0000fc000006⟩
  | 5 => ⟨36, 40, 12, 0xf1fb000000000a000005050000fb00f1f1f1ece2e2d8d800eefa000000000c000006060000fa00eeeeeee800dcd00000⟩
  | 6 => ⟨41, 49, 10, 0xdcedfd0af1fa040dfe0307080704020004fef6ebf9eadc00e3eef900f9fc010506060500100700f80c00f30000eb0000⟩
  | 7 => ⟨50, 60, 10, 0xe4edfdfbeafafb04fafd0700050b0100110500ea0d00e300edf50300edfe000afe000800020900000d00f90000f40000⟩
  | 8 => ⟨61, 69, 8, 0xecfff90af8f60400f501000700020500050500f30400ec00f6fdfb00fafd0001fe000400000700000b00000000000000⟩
  | 9 => ⟨70, 85, 5, 0x7010200fc00fe00fdfd0002fc0003000005000008000000fd00fd0000fd0000fc000000000100000300000000000000⟩
  | 10 => ⟨86, 112, 4, 0x40300000300fe0000fe0000fd0000000000000000000000080000000000000000000000000000000000000000000000⟩
  | _ => ⟨113, 154, 1, 0⟩

def coeff (z : Cert) (k : Cell) : ℤ :=
  let v := (z.bits >>> (8*k.val)) % 256
  if v < 128 then (v : ℤ) else (v : ℤ) - 256

def residual (z : Cert) (c : Cell) : ℤ :=
  z.q * lin c - ∑ k : Cell, coeff z k * phi k c

def bound (z : Cert) : ℤ := ∑ c : Cell, mass c * |residual z c|

theorem check : ∀ i : Fin 12, let z := cert i
    0 < z.q ∧ (∀ k : Cell, coeff z k ≠ 0 → z.hi < cost k) ∧
    bound z ^ 2 ≤ (z.lo : ℤ) * (1024*(z.q : ℤ))^2 := by decide

theorem cover : ∀ d : Fin 155, ∃ i : Fin 12,
    (cert i).lo ≤ d.val ∧ d.val ≤ (cert i).hi := by decide

theorem layer (d : Fin 155) (g : Cell → ℝ)
    (hg : ∀ c, |g c| ≤ (mass c : ℝ))
    (hz : ∀ k, d.val < cost k → ∑ c, g c * (phi k c : ℝ) = 0) :
    (∑ c, g c * (lin c : ℝ)) ≤ 1024 * Real.sqrt (d.val : ℝ) := by
  obtain ⟨i, hlo, hhi⟩ := cover d
  let z := cert i
  obtain ⟨hq, hrows, hbound⟩ := check i
  change 0 < z.q at hq
  change ∀ k, coeff z k ≠ 0 → z.hi < cost k at hrows
  change bound z ^ 2 ≤ (z.lo : ℤ) * (1024 * (z.q : ℤ))^2 at hbound
  have pos : 0 < (z.q : ℝ) := by exact_mod_cast hq
  have zero : (∑ c : Cell, ∑ k : Cell, (coeff z k : ℝ) *
      (g c * (phi k c : ℝ))) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    rw [← Finset.mul_sum]
    by_cases h : coeff z k = 0
    · simp [h]
    · rw [hz k (lt_of_le_of_lt hhi (hrows k h)), mul_zero]
  have idn : (∑ c : Cell, g c * (residual z c : ℝ)) =
      (z.q : ℝ) * ∑ c : Cell, g c * (lin c : ℝ) := calc
    _ = ∑ c : Cell, ((z.q : ℝ)*(g c*(lin c : ℝ)) -
        ∑ k : Cell, (coeff z k : ℝ)*(g c*(phi k c : ℝ))) := by
      apply Finset.sum_congr rfl
      intro c _
      simp [residual, mul_sub, Finset.mul_sum, mul_left_comm]
    _ = _ := by rw [Finset.sum_sub_distrib, zero, sub_zero, Finset.mul_sum]
  have hu : (∑ c : Cell, g c * (residual z c : ℝ)) ≤ (bound z : ℝ) := by
    unfold bound
    push_cast
    apply Finset.sum_le_sum
    intro c _
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hg c) (abs_nonneg _)
  have hs : (bound z : ℝ)^2 ≤ (z.lo : ℝ) * (1024*(z.q : ℝ))^2 := by
    exact_mod_cast hbound
  have hd : (z.lo : ℝ) ≤ (d.val : ℝ) := by exact_mod_cast hlo
  have hs' : (bound z : ℝ)^2 ≤ ((1024*(z.q : ℝ))*Real.sqrt (d.val : ℝ))^2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ ≤ (z.lo : ℝ) * (1024*(z.q : ℝ))^2 := hs
      _ ≤ (d.val : ℝ) * (1024*(z.q : ℝ))^2 :=
        mul_le_mul_of_nonneg_right hd (sq_nonneg _)
      _ = _ := mul_comm _ _
  have hb : (bound z : ℝ) ≤ (1024*(z.q : ℝ))*Real.sqrt (d.val : ℝ) := by
    by_contra! h
    have hh := mul_self_lt_mul_self (show 0 ≤ (1024*(z.q : ℝ))*Real.sqrt (d.val : ℝ)
      by positivity) h
    nlinarith only [hh, hs']
  apply (mul_le_mul_iff_of_pos_left pos).mp
  rw [← idn]
  exact (hu.trans hb).trans_eq (by ring)

abbrev Pt := Cube (Fin 10)
def five : Finset (Fin 10) := {2,3,4,5,6}
def three : Finset (Fin 10) := {7,8,9}
def wt (i : Fin 10) : ℕ :=
  if i.val = 0 then 6 else if i.val = 1 then 5 else if i.val < 7 then 3 else 4
def wcost (s : Finset (Fin 10)) := ∑ i ∈ s, wt i ^ 2
def zs (v : Bool) : ℤ := if v then -1 else 1
def charZ (s : Finset (Fin 10)) (x : Pt) : ℤ := ∏ i ∈ s, zs (x i)
def cell (x : Pt) : Cell :=
  ⟨((if x 1 ≠ x 0 then 24 else 0) +
    4*(five.filter (fun i => x i ≠ x 0)).card +
    (three.filter (fun i => x i ≠ x 0)).card) % 48, Nat.mod_lt _ (by decide)⟩
def fiber (c : Cell) := (Finset.univ : Finset Pt).filter (fun x => cell x = c)
def support (k : Cell) (J T : Finset (Fin 10)) : Finset (Fin 10) :=
  (if a k = 1 then {0} else ∅) ∪ (if b k = 1 then {1} else ∅) ∪ J ∪ T
def rowZ (k : Cell) (x : Pt) : ℤ :=
  ∑ J ∈ five.powersetCard (j k), ∑ T ∈ three.powersetCard (l k),
    charZ (support k J T) x

noncomputable def grouped (f : Pt → ℝ) (c : Cell) :=
  ∑ x ∈ fiber c, f x * (zs (x 0) : ℝ)

theorem regroup (f : Pt → ℝ) (p : Cell → ℤ) :
    ∑ c, grouped f c * (p c : ℝ) =
    ∑ x, f x * ((zs (x 0) * p (cell x) : ℤ) : ℝ) := by
  simp only [grouped, fiber, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul, mul_assoc]

theorem coeffScale (f : Pt → ℝ) (s : Finset (Fin 10)) :
    1024 * fourierCoeff f s = ∑ x, f x * (charZ s x : ℝ) := by
  have hsign (v : Bool) : (zs v : ℝ) = sign v := by
    cases v <;> norm_num [zs, sign]
  have he (x : Pt) : (charZ s x : ℝ) = character s x := by
    simp [charZ, character, hsign]
  have hc : Fintype.card Pt = 1024 := by norm_num [Pt, Cube, Fintype.card_fun]
  simp only [coeffAvg (inferInstance : Fintype Pt), average, hc, he]
  norm_num [← mul_assoc]

theorem fiber_profile : ∀ c : Cell, ((fiber c).card : ℤ) = mass c := by decide

theorem linear_profile : ∀ x : Pt,
    (∑ i, (wt i : ℤ) * zs (x i)) = zs (x 0) * lin (cell x) := by decide

theorem cost_profile : ∀ k : Cell, ∀ J ∈ five.powersetCard (j k),
    ∀ T ∈ three.powersetCard (l k), wcost (support k J T) = cost k := by decide

theorem row_profile : ∀ k : Cell, ∀ x : Pt,
    rowZ k x = zs (x 0) * phi k (cell x) := by decide

theorem cube_cap (d : Fin 155) (f : Pt → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hz : ∀ s, d.val < wcost s → fourierCoeff f s = 0) :
    (∑ i, (wt i : ℝ) * fourierCoeff f {i}) ≤ Real.sqrt (d.val : ℝ) := by
  have hg (c : Cell) : |grouped f c| ≤ (mass c : ℝ) := by
    have hcard : ((fiber c).card : ℝ) = (mass c : ℝ) := by exact_mod_cast fiber_profile c
    have one (x : Pt) : |f x * (zs (x 0) : ℝ)| ≤ 1 := by
      cases h : x 0 <;> simpa [zs, h] using hf x
    apply abs_le.mpr
    constructor
    · have h := Finset.sum_le_sum (s := fiber c) (fun x _ => (abs_le.mp (one x)).1)
      simpa [grouped, nsmul_eq_mul, hcard] using h
    · have h := Finset.sum_le_sum (s := fiber c) (fun x _ => (abs_le.mp (one x)).2)
      simpa [grouped, nsmul_eq_mul, hcard] using h
  have hzero (k : Cell) (hk : d.val < cost k) :
      ∑ c, grouped f c * (phi k c : ℝ) = 0 := by
    rw [regroup]
    simp_rw [← row_profile k]
    simp only [rowZ, Int.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro J hJ
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro T hT
    rw [← coeffScale, hz _ (by rwa [cost_profile k J hJ T hT]), mul_zero]
  have hid : 1024 * (∑ i, (wt i : ℝ) * fourierCoeff f {i}) =
      ∑ c, grouped f c * (lin c : ℝ) := by
    rw [regroup]
    simp_rw [← linear_profile]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = (wt i : ℝ) * (1024 * fourierCoeff f {i}) := by ring
      _ = _ := by
        rw [coeffScale, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        simp [charZ, mul_left_comm]
  have h := layer d (grouped f) hg hzero
  rw [← hid] at h
  linarith only [h]

theorem max_cost : ∀ s : Finset (Fin 10), wcost s ≤ 154 := by decide

theorem noWin (d : ℕ) (f : Pt → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hz : ∀ s, d < wcost s → fourierCoeff f s = 0) :
    (∑ i, (wt i : ℝ) * fourierCoeff f {i}) ≤ Real.sqrt (d : ℝ) := by
  let t : Fin 155 := ⟨min d 154, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have h := cube_cap t f hf (by
    intro s hs
    change min d 154 < wcost s at hs
    by_cases hd : d ≤ 154
    · exact hz s (by simpa only [min_eq_left hd] using hs)
    · rw [min_eq_right (show 154 ≤ d by omega)] at hs
      exact (not_lt_of_ge (max_cost s) hs).elim)
  apply h.trans
  apply Real.sqrt_le_sqrt
  change ((min d 154 : ℕ) : ℝ) ≤ (d : ℝ)
  exact_mod_cast min_le_left d 154

end TenWeight
```

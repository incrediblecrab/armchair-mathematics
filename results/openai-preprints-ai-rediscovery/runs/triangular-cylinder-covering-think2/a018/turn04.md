```lean
namespace TetraMetricSearch

/-- Edges are ordered 01, 02, 03, 12, 13, 23. Squared edge lengths are
normalized so that a regular tetrahedron has all six entries equal to one. -/
def ends : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

def pairProd (d : Fin 4 → ℝ) (e : Fin 6) : ℝ :=
  d (ends e).1 * d (ends e).2

noncomputable def refSq (d : Fin 4 → ℝ) : ℝ :=
  ((d 0)^2 + (d 1)^2 + (d 2)^2 + (d 3)^2)/2

noncomputable def response (d : Fin 4 → ℝ) (e : Fin 6) : ℝ :=
  pairProd d e / refSq d

noncomputable def stress {m : ℕ} (p : Fin m → ℝ) (d : Fin m → Fin 4 → ℝ)
    (e : Fin 6) : ℝ :=
  ∑ i, p i * response (d i) e

noncomputable def metricPrice {m : ℕ} (p : Fin m → ℝ) (d : Fin m → Fin 4 → ℝ)
    (E : Fin 6 → ℝ) : ℝ :=
  ∑ i, p i / Real.sqrt (1 + ∑ e, (1-E e) * response (d i) e)

private theorem response_bound (d : Fin 4 → ℝ) (hq : 0 < refSq d) (e : Fin 6) :
    |response d e| ≤ 1 := by
  rw [response, abs_div, abs_of_pos hq, div_le_one hq]
  have H (a b : ℝ) (h : a^2 + b^2 ≤ 2*refSq d) : |a*b| ≤ refSq d := by
    rw [abs_le]
    constructor <;> nlinarith only [h, sq_nonneg (a+b), sq_nonneg (a-b)]
  fin_cases e <;> apply H <;> unfold refSq <;>
    nlinarith only [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2), sq_nonneg (d 3)]

private theorem tangent {r : ℝ} (hr : 0 < 1+r) :
    1-r/2 ≤ 1/Real.sqrt (1+r) := by
  let y := Real.sqrt (1+r)
  have hy : 0 < y := Real.sqrt_pos.mpr hr
  have he : y^2 = 1+r := Real.sq_sqrt hr.le
  change 1-r/2 ≤ 1/y
  apply (le_div_iff₀ hy).mpr
  rw [show r = y^2-1 by linarith only [he]]
  nlinarith only [mul_nonneg (sq_nonneg (y-1)) (show 0 ≤ y+2 by positivity)]

private theorem quadratic_upper {r : ℝ} (hr : -(1/2 : ℝ) ≤ r) :
    1/Real.sqrt (1+r) ≤ 1-r/2+r^2 := by
  let y := Real.sqrt (1+r)
  have hp : 0 < 1+r := by linarith
  have hy : 0 < y := Real.sqrt_pos.mpr hp
  have he : y^2 = 1+r := Real.sq_sqrt hp.le
  have hc : 0 ≤ y^3+2*y^2+y/2-1 := by
    nlinarith only [he, hr, hy.le, pow_nonneg hy.le 3]
  change 1/y ≤ 1-r/2+r^2
  apply (div_le_iff₀ hy).mpr
  rw [show r = y^2-1 by linarith only [he]]
  nlinarith only [mul_nonneg (sq_nonneg (y-1)) hc]

/-- If all six stresses are nonpositive, no change of the Euclidean metric
with diameter normalized to one can improve this menu's regular price. -/
theorem six_stress_lower {m : ℕ} (p : Fin m → ℝ) (d : Fin m → Fin 4 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∀ e, stress p d e ≤ 0)
    (E : Fin 6 → ℝ) (hE : ∀ e, E e ≤ 1)
    (hpos : ∀ i, 0 < 1 + ∑ e, (1-E e)*response (d i) e) :
    (∑ i, p i) ≤ metricPrice p d E := by
  let r (i : Fin m) := ∑ e, (1-E e)*response (d i) e
  have hn : (∑ i, p i * r i) ≤ 0 := by
    dsimp only [r]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_nonpos
    intro e _
    calc
      (∑ i, p i * ((1-E e)*response (d i) e)) = (1-E e)*stress p d e := by
        rw [stress, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hE e)) (hs e)
  calc
    (∑ i, p i) ≤ (∑ i, p i) - (∑ i, p i*r i)/2 := by linarith only [hn]
    _ = ∑ i, p i*(1-r i/2) := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ metricPrice p d E := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [div_eq_mul_inv,one_mul,r] using
        mul_le_mul_of_nonneg_left (tangent (hpos i)) (hp i)

noncomputable def edgeSq (v : Fin 4 → Space) (e : Fin 6) : ℝ :=
  ‖v (ends e).1 - v (ends e).2‖^2

/-- Identifies the denominator in `metricPrice` with the squared ratio of
the new and old lengths of the actual barycentric direction. -/
theorem physical_squared_ratio (v : Fin 4 → Space) (d : Fin 4 → ℝ)
    (hd : ∑ j, d j = 0) (hq : 0 < refSq d) :
    ‖∑ j, d j • v j‖^2 / refSq d =
      1 + ∑ e, (1-edgeSq v e)*response d e := by
  have h3 : d 3 = -(d 0+d 1+d 2) := by
    simp [Fin.sum_univ_succ] at hd
    linarith
  have h : ‖∑ j, d j • v j‖^2 =
      refSq d + ∑ e, (1-edgeSq v e)*pairProd d e := by
    simp [refSq, edgeSq, ends, pairProd, Fin.sum_univ_succ, norm_add_sq_real,
      norm_sub_sq_real, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, h3] <;> ring
  rw [h, add_div, div_self hq.ne', Finset.sum_div]
  simp only [response, mul_div_assoc]

private def pt (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]

private theorem dist_sq (x y z X Y Z : ℝ) :
    ‖pt x y z - pt X Y Z‖^2 = (x-X)^2+(y-Y)^2+(z-Z)^2 := by
  let v := pt x y z - pt X Y Z
  have h : ‖v‖^2 = ∑ j : Fin 3, (v j)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    change (∑ j : Fin 3, v j * v j) = _
    simp only [sq]
  calc
    _ = ∑ j : Fin 3, (v j)^2 := h
    _ = _ := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      change (x-X)^2+((y-Y)^2+(z-Z)^2) = _
      ring

noncomputable def shortTetra (e : Fin 6) (t : ℝ) : Fin 4 → Space :=
  let a := Real.sqrt (1-t)/2
  let b := Real.sqrt (2+t)/2
  let A := pt a 0 0
  let B := pt (-a) 0 0
  let C := pt 0 (1/2) b
  let D := pt 0 (-(1/2)) b
  (![![A,B,C,D], ![A,C,B,D], ![A,C,D,B], ![C,A,B,D], ![C,A,D,B], ![C,D,A,B]]
    : Fin 6 → Fin 4 → Space) e

set_option maxHeartbeats 2000000 in
theorem shortTetra_edges (e j : Fin 6) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    edgeSq (shortTetra e t) j = if j = e then 1-t else 1 := by
  have h₁ := Real.sq_sqrt (sub_nonneg.mpr ht')
  have h₂ := Real.sq_sqrt (show 0 ≤ 2+t by linarith)
  fin_cases e <;> fin_cases j <;>
    norm_num [edgeSq, ends, shortTetra, dist_sq] <;> nlinarith only [h₁,h₂]

/-- Constructive descent test for a candidate cover. `p i` is its regular
price contribution and `d i` its barycentric direction. A positive stress
gives an explicit shortening of just that edge, leaving the other five
edges at length one. The certified saving can be compared directly with
the excess of the candidate's regular price over the target. -/
theorem one_edge_shortening {m : ℕ} (p : Fin m → ℝ) (d : Fin m → Fin 4 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < refSq (d i)) (e : Fin 6)
    (hg : 0 < stress p d e) :
    let B := ∑ i, p i
    let G := stress p d e
    let t := G/(4*B)
    0 < t ∧ t ≤ 1/4 ∧
      metricPrice p d (edgeSq (shortTetra e t)) ≤ B-G^2/(16*B) := by
  intro B G t
  let f (i : Fin m) := response (d i) e
  have hf (i : Fin m) := abs_le.mp (response_bound (d i) (hq i) e)
  have hG : G ≤ B := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_of_le_one_right (hp i) (hf i).2
  have hG₀ : 0 < G := hg
  have hB : 0 < B := hG₀.trans_le hG
  have ht : 0 < t := div_pos hG₀ (by positivity)
  have ht' : t ≤ 1/4 := (div_le_iff₀ (show 0 < 4*B by positivity)).mpr (by linarith)
  refine ⟨ht, ht', ?_⟩
  have hs (i : Fin m) :
      (∑ j, (1-edgeSq (shortTetra e t) j)*response (d i) j) = t*f i := by
    rw [Finset.sum_eq_single e]
    · simp [shortTetra_edges e e ht.le (show t ≤ 1 by linarith), f]
    · intro j _ hj
      simp [shortTetra_edges e j ht.le (show t ≤ 1 by linarith), hj]
    · simp
  have row (i : Fin m) :
      p i / Real.sqrt (1+t*f i) ≤ p i*(1-t*f i/2+t^2) := by
    have hl : -1 ≤ f i := (hf i).1
    have hu : f i ≤ 1 := (hf i).2
    have hr : -(1/2 : ℝ) ≤ t*f i := by
      nlinarith only [ht', mul_nonneg ht.le (show 0 ≤ f i+1 by linarith)]
    have hsq : (t*f i)^2 ≤ t^2 := by
      rw [mul_pow]
      have hh : (f i)^2 ≤ 1 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+f i by linarith)]
      exact mul_le_of_le_one_right (sq_nonneg t) hh
    have H := (quadratic_upper hr).trans
      (show 1-t*f i/2+(t*f i)^2 ≤ 1-t*f i/2+t^2 by linarith only [hsq])
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left H (hp i)
  calc
    metricPrice p d (edgeSq (shortTetra e t)) =
        ∑ i, p i / Real.sqrt (1+t*f i) := by simp only [metricPrice, hs]
    _ ≤ ∑ i, p i*(1-t*f i/2+t^2) := Finset.sum_le_sum fun i _ => row i
    _ = B - t/2*G + t^2*B := by
      change _ = (∑ i, p i) - t/2*(∑ i, p i*f i) + t^2*(∑ i, p i)
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = B-G^2/(16*B) := by
      dsimp only [t]
      field_simp [hB.ne'] <;> ring

end TetraMetricSearch
```

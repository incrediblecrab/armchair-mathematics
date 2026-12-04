```lean
namespace BookDeletionProfile
noncomputable section

-- s is the integer blowup scale, v its mean, w its variance,
-- and m is the third moment of s/v.
def q (v H w : ℝ) : ℝ := -2 + (400-H)*v/200 + 802*w/v

def share (v H w m : ℝ) : ℝ :=
  (93*v + 3 + 2*q v H w - 6000*m*v/H)/(120*v)

theorem slope_bounds {v H w : ℝ} (hv : 20 ≤ v) (hl : 700 ≤ H) (hu : H ≤ 900)
    (hw : 0 ≤ w) (hw' : w ≤ 1/4) :
    -2-5*v/2 ≤ q v H w ∧ q v H w ≤ -v := by
  have hp : 0 < v := by linarith
  have h0 : 0 ≤ 802*w/v := by positivity
  have h1 : 802*w/v ≤ 2+v/2 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) hp.le]
  unfold q
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) hp.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl) hp.le]

theorem share_bounds {v H w m : ℝ} (hv : 20 ≤ v) (hl : 700 ≤ H) (hu : H ≤ 900)
    (hw : 0 ≤ w) (hw' : w ≤ 1/4) (hm : 4/5 ≤ m) (hm' : m ≤ 6/5) :
    1/2 < share v H w m ∧ share v H w m < 3/4 := by
  obtain ⟨hlq,huq⟩ := slope_bounds hv hl hu hw hw'
  have hp : 0 < v := by linarith
  have hH : 0 < H := by linarith
  have h1 : 4*v ≤ 6000*m*v/H := by
    apply (le_div_iff₀ hH).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) hp.le, mul_nonneg (sub_nonneg.mpr hu) hp.le]
  have h2 : 6000*m*v/H ≤ 12*v := by
    apply (div_le_iff₀ hH).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') hp.le, mul_nonneg (sub_nonneg.mpr hl) hp.le]
  unfold share
  have hden : 0 < 120*v := by positivity
  exact ⟨(lt_div_iff₀ hden).mpr (by linarith), (div_lt_iff₀ hden).mpr (by linarith)⟩

theorem cube_bounds {x : ℝ} (hl : 20/21 ≤ x) (hu : x ≤ 21/20) :
    4/5 ≤ x^3 ∧ x^3 ≤ 6/5 := by
  have hx : 0 ≤ x := by linarith
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20/21) hl 3
  have h₂ := pow_le_pow_left₀ hx hu 3
  constructor <;> norm_num at * <;> linarith

-- theta = v/s. A mixture of the j=1 and j=15 components achieves
-- the required triangle incidence without introducing any zero-codegree edge.
theorem bundle_feasible {θ H g h : ℝ} (ht : 20/21 ≤ θ) (ht' : θ ≤ 21/20)
    (hl : 700 ≤ H) (hu : H ≤ 900) (hg : 1/4 ≤ g) (hg' : g ≤ 3/4)
    (hh : 19 ≤ h) (hh' : h ≤ 21) :
    1 < (2*H*g*θ^2-10*h)/90 ∧ (2*H*g*θ^2-10*h)/90 < 15 := by
  have hθ : 0 ≤ θ := by linarith
  have hg0 : 0 ≤ g := by linarith
  have h₁ := mul_le_mul hl hg (by norm_num : (0:ℝ) ≤ 1/4) (by linarith : 0 ≤ H)
  have h₂ := mul_le_mul hu hg' hg0 (by norm_num : (0:ℝ) ≤ 900)
  have l := mul_le_mul h₁ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20/21) ht 2)
    (by norm_num : (0:ℝ) ≤ (20/21)^2) (mul_nonneg (by linarith) hg0)
  have u := mul_le_mul h₂ (pow_le_pow_left₀ hθ ht' 2) (sq_nonneg θ)
    (by norm_num : (0:ℝ) ≤ 900*(3/4))
  constructor <;> linarith

theorem neutral_density (v H w m : ℝ) (hv : 0 < v) (hH : 0 < H) :
    let A := 400*v+1
    let B := 2*(160400*(v^2+w)-H*v^2)/(400*v)
    let C := 3*((369+40*share v H w m)*v + 2000*m*v/H)
    B-2*A = q v H w ∧ 2*B-A-C = 0 := by
  dsimp only
  unfold share q
  constructor <;> field_simp [hv.ne', hH.ne'] <;> ring

end
end BookDeletionProfile
```

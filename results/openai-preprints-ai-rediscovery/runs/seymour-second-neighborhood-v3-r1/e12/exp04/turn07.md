```lean
namespace ParityRadius

open Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

def radius (D : Matrix I I ℚ) (g : I → ℚ) (i : I) : ℚ :=
  ∑ j, |D i j| * g j

-- The two parity weights in layer i are w i + y i and w i - y i.
-- Touching a face keeps every layer total fixed and every gap strict.
def Touches (A : Matrix I I ℚ) (w g : I → ℚ) (r : I) : Prop :=
  ∃ y : I → ℚ, |y r| = w r ∧ (∀ i, |y i| ≤ w i) ∧
    ∀ i, |(A *ᵥ y) i| < g i

private theorem box_bound (D : Matrix I I ℚ) (u g : I → ℚ)
    (hu : ∀ j, |u j| ≤ g j) (i : I) :
    |(D *ᵥ u) i| ≤ radius D g i := by
  have hm (j : I) : |D i j * u j| ≤ |D i j| * g j := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
  change |∑ j, D i j * u j| ≤ ∑ j, |D i j| * g j
  apply abs_le.mpr
  constructor
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => by linarith [hm j, neg_le_abs (D i j * u j)]
  · exact Finset.sum_le_sum fun j _ => (le_abs_self _).trans (hm j)

theorem touch_at_peak (A D : Matrix I I ℚ) (hAD : A * D = 1)
    (w g : I → ℚ) (hw : ∀ i, 0 < w i) (hg : ∀ i, 0 < g i) (r : I)
    (hbad : w r < radius D g r)
    (hmax : ∀ i, radius D g i / w i ≤ radius D g r / w r) :
    Touches A w g r := by
  classical
  let u (j : I) := if 0 ≤ D r j then g j else -g j
  have habs (j : I) : |u j| = g j := by
    dsimp only [u]
    split <;> simp [abs_of_pos (hg j)]
  have hit : (D *ᵥ u) r = radius D g r := by
    change (∑ j, D r j * u j) = ∑ j, |D r j| * g j
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : 0 ≤ D r j
    · simp [u, h, abs_of_nonneg h]
    · simp [u, h, abs_of_neg (lt_of_not_ge h)]
  let t := w r / radius D g r
  have hr : 0 < radius D g r := (hw r).trans hbad
  have ht : 0 < t := div_pos (hw r) hr
  have ht₁ : t < 1 := (div_lt_iff₀ hr).mpr (by simpa using hbad)
  let y (i : I) := t * (D *ᵥ u) i
  have hy (i : I) : |y i| = t * |(D *ᵥ u) i| := by
    simp [y, abs_mul, abs_of_pos ht]
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [hy, hit, abs_of_pos hr]
    exact div_mul_cancel₀ _ hr.ne'
  · intro i
    have hc := (div_le_div_iff₀ (hw i) (hw r)).mp (hmax i)
    rw [hy]
    calc
      _ ≤ t * radius D g i := mul_le_mul_of_nonneg_left
        (box_bound D u g (fun j => (habs j).le) i) ht.le
      _ = (radius D g i * w r) / radius D g r := by dsimp only [t]; ring
      _ ≤ w i := (div_le_iff₀ hr).mpr (by simpa only [mul_comm] using hc)
  · intro i
    have he : A *ᵥ (D *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, hAD, Matrix.one_mulVec]
    have hi : (A *ᵥ y) i = t * u i := calc
      _ = t * (A *ᵥ (D *ᵥ u)) i := by
        change (∑ j, A i j * (t * (D *ᵥ u) j)) = t * ∑ j, A i j * (D *ᵥ u) j
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [he]
    rw [hi, abs_mul, abs_of_pos ht, habs]
    simpa using mul_lt_mul_of_pos_right ht₁ (hg i)

theorem fixed_totals_iff (A D : Matrix I I ℚ)
    (hAD : A * D = 1) (hDA : D * A = 1)
    (w g : I → ℚ) (hw : ∀ i, 0 < w i) (hg : ∀ i, 0 < g i) :
    (∃ r, Touches A w g r) ↔ ∃ i, w i < radius D g i := by
  classical
  constructor
  · rintro ⟨r, y, he, _, hy⟩
    let u := A *ᵥ y
    have hback : D *ᵥ u = y := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, hDA, Matrix.one_mulVec]
    obtain ⟨j, hj⟩ : ∃ j, D r j ≠ 0 := by
      by_contra! h
      have hzero : (D *ᵥ u) r = 0 := by
        change (∑ j, D r j * u j) = 0
        simp [h]
      rw [hback] at hzero
      rw [hzero, abs_zero] at he
      exact (hw r).ne' he.symm
    refine ⟨r, ?_⟩
    calc
      w r = |(D *ᵥ u) r| := by rw [hback, he]
      _ ≤ radius D (fun k => |u k|) r := box_bound D u _ (fun _ => le_rfl) r
      _ < radius D g r := by
        apply Finset.sum_lt_sum
        · exact fun k _ => mul_le_mul_of_nonneg_left (hy k).le (abs_nonneg _)
        · exact ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (hy j) (abs_pos.mpr hj)⟩
  · rintro ⟨b, hb⟩
    have hs : (Finset.univ : Finset I).Nonempty := ⟨b, Finset.mem_univ _⟩
    obtain ⟨r, _, hm⟩ := Finset.exists_max_image Finset.univ
      (fun i => radius D g i / w i) hs
    have h₁ : (1 : ℚ) < radius D g b / w b :=
      (lt_div_iff₀ (hw b)).mpr (by simpa using hb)
    have h₂ := (lt_div_iff₀ (hw r)).mp (h₁.trans_le (hm b (Finset.mem_univ _)))
    exact ⟨r, touch_at_peak A D hAD w g hw hg r (by simpa using h₂)
      (fun i => hm i (Finset.mem_univ _))⟩

end ParityRadius
```

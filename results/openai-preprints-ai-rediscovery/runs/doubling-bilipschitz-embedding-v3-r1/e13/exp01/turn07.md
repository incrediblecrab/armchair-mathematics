```lean
namespace BoxBinary

def SqTriangle (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y z : X, dist x z ^ 2 ≤ dist x y ^ 2 + dist y z ^ 2

theorem sqTriangle_of_binary_slice {X I : Type*} [PseudoMetricSpace X] [Fintype I]
    (u : X → I → ℝ)
    (hd : ∀ x y, dist x y ^ 2 = ∑ i, (u x i - u y i)^2)
    (levels : ∀ i, ∃ a b : ℝ, ∀ x, u x i = a ∨ u x i = b) :
    SqTriangle X := by
  intro x y z
  simp only [hd, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨a, b, hi⟩ := levels i
  rcases hi x with hx | hx <;> rcases hi y with hy | hy <;>
    rcases hi z with hz | hz <;> rw [hx, hy, hz] <;>
    nlinarith only [sq_nonneg (a-b), sq_nonneg (b-a)]

theorem single_scale {X C J : Type*} [PseudoMetricSpace X]
    (tri : SqTriangle X) (A : Set X) (R : ℝ) (hR : 0 < R)
    (p : C → X) (col : C → J)
    (cover : ∀ x ∈ A, ∃ c, dist x (p c) ≤ R/2)
    (sep : ∀ c e, c ≠ e → col c = col e → 8*R ≤ dist (p c) (p e)) :
    ∃ G : J → X → ℝ,
      (∀ j x, 0 ≤ G j x ∧ G j x ≤ R) ∧
      (∀ j x y, |G j x - G j y| ≤ dist x y ^ 2 / R) ∧
      ∀ x ∈ A, ∀ y, 2*R ≤ dist x y → dist x y ≤ 4*R →
        ∃ j, 3*R/4 ≤ |G j x - G j y| := by
  classical
  let V (j : J) (x : X) : Set ℝ :=
    {z | z = R ∨ ∃ c, col c = j ∧ z = dist x (p c)^2 / R}
  have ne (j : J) (x : X) : (V j x).Nonempty := ⟨R, Or.inl rfl⟩
  have pos (j : J) (x : X) (z : ℝ) (hz : z ∈ V j x) : 0 ≤ z := by
    rcases hz with h | ⟨c, _, h⟩
    · exact h ▸ hR.le
    · rw [h]
      positivity
  have bd (j : J) (x : X) : BddBelow (V j x) := ⟨0, fun z hz => pos j x z hz⟩
  let G (j : J) (x : X) := sInf (V j x)
  have cap (j : J) (x : X) : G j x ≤ R := csInf_le (bd j x) (Or.inl rfl)
  have upper (j : J) (x : X) (c : C) (hc : col c = j) :
      G j x ≤ dist x (p c)^2 / R :=
    csInf_le (bd j x) (Or.inr ⟨c, hc, rfl⟩)
  have lower (j : J) (x : X) (L : ℝ) (hl : L ≤ R)
      (hc : ∀ c, col c = j → L ≤ dist x (p c)^2 / R) : L ≤ G j x := by
    apply le_csInf (ne j x)
    rintro z (h | ⟨c, he, h⟩)
    · rwa [h]
    · rw [h]
      exact hc c he
  have one (j : J) (x y : X) : G j x - dist x y^2 / R ≤ G j y := by
    refine lower j y _ ?_ ?_
    · linarith only [cap j x, div_nonneg (sq_nonneg (dist x y)) hR.le]
    · intro c hc
      have t := div_le_div_of_nonneg_right (tri x y (p c)) hR.le
      rw [add_div] at t
      linarith only [upper j x c hc, t]
  refine ⟨G, fun j x => ⟨le_csInf (ne j x) (pos j x), cap j x⟩, ?_, ?_⟩
  · intro j x y
    have H := one j y x
    rw [dist_comm y x] at H
    exact abs_le.mpr ⟨by linarith only [H], by linarith only [one j x y]⟩
  · intro x hx y hlo hhi
    obtain ⟨c, hc⟩ := cover x hx
    have small : G (col c) x ≤ R/4 := by
      apply (upper (col c) x c rfl).trans
      apply (div_le_iff₀ hR).mpr
      nlinarith only [pow_le_pow_left₀ dist_nonneg hc 2]
    have far (e : C) (he : col e = col c) : R ≤ dist y (p e) := by
      by_cases h : c = e
      · subst e
        have t := dist_triangle x (p c) y
        rw [dist_comm (p c) y] at t
        linarith only [t, hlo, hc, hR]
      · have t := dist_triangle (p c) x (p e)
        rw [dist_comm (p c) x] at t
        linarith only [sep c e h he.symm, t, dist_triangle x y (p e), hc, hhi, hR]
    have sat : R ≤ G (col c) y := by
      refine lower _ _ _ le_rfl ?_
      intro e he
      apply (le_div_iff₀ hR).mpr
      nlinarith only [pow_le_pow_left₀ hR.le (far e he) 2]
    exact ⟨col c, by linarith only [small, sat, neg_abs_le (G (col c) x - G (col c) y)]⟩

-- Use six residue classes of dyadic scales. Within one class s i is the
-- partial sum of the signed coordinate differences for a fixed pair.
theorem lacunary_chart_estimates (h s : ℕ → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hp : ∀ i, 0 < h i) (step : ∀ i, 64*h i ≤ h (i+1))
    (osc : ∀ i, |s (i+1) - s i| ≤ h i)
    (smooth : ∀ i, |s (i+1) - s i| ≤ d^2 / h i) (n : ℕ) :
    |s n - s 0| ≤ 3*d ∧
      ∀ m < n, d ≤ 4*h m → 3*h m/4 ≤ |s (m+1) - s m| →
        d ≤ 12*|s n - s 0| := by
  have tri (a b c : ℝ) : |a-c| ≤ |a-b| + |b-c| := by
    calc
      |a-c| = |(a-b)+(b-c)| := by congr 1 <;> ring
      _ ≤ _ := abs_add_le ..
  have prefix (m : ℕ) : 63*|s m - s 0| ≤ h m := by
    induction m with
    | zero => simpa using (hp 0).le
    | succ m ih =>
      linarith only [tri (s (m+1)) (s m) (s 0), osc m, ih, step m]
  have debt (i : ℕ) : 64*(d^2 / h (i+1)) ≤ d^2 / h i := by
    rw [← mul_div_assoc, div_le_div_iff₀ (hp (i+1)) (hp i)]
    nlinarith only [mul_le_mul_of_nonneg_left (step i) (sq_nonneg d)]
  have tail (m k : ℕ) (hm : m ≤ k) :
      63*|s k - s m| ≤ 64*(d^2/h m - d^2/h k) := by
    induction k with
    | zero =>
      have he : m = 0 := by omega
      simp [he]
    | succ k ih =>
      by_cases hmk : m ≤ k
      · linarith only [tri (s (k+1)) (s k) (s m), ih hmk, smooth k, debt k]
      · have he : m = k+1 := by omega
        simp [he]
  have cut (k : ℕ) : ∃ m ≤ k,
      (m = 0 ∨ ∃ l, m = l+1 ∧ h l ≤ d) ∧ (m = k ∨ d ≤ h m) := by
    induction k with
    | zero => exact ⟨0, le_rfl, Or.inl rfl, Or.inl rfl⟩
    | succ k ih =>
      by_cases hh : h k ≤ d
      · exact ⟨k+1, le_rfl, Or.inr ⟨k, rfl, hh⟩, Or.inl rfl⟩
      · obtain ⟨m, hm, left, right⟩ := ih
        refine ⟨m, Nat.le_succ_of_le hm, left, Or.inr ?_⟩
        rcases right with he | hdm
        · rw [he]
          exact le_of_not_ge hh
        · exact hdm
  have nonneg (k : ℕ) : 0 ≤ d^2/h k := div_nonneg (sq_nonneg d) (hp k).le
  constructor
  · obtain ⟨m, hm, left, right⟩ := cut n
    have fine : 63*|s m - s 0| ≤ 64*d := by
      rcases left with he | ⟨l, he, hl⟩
      · simpa [he] using (show 0 ≤ 64*d by positivity)
      · rw [he]
        linarith only [tri (s (l+1)) (s l) (s 0), prefix l, osc l, hl]
    rcases right with he | hdm
    · rw [he] at fine
      linarith only [fine, hd]
    · have hcap : d^2 / h m ≤ d := by
        apply (div_le_iff₀ (hp m)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hdm hd]
      linarith only [tri (s n) (s m) (s 0), fine, tail m n hm, hcap, nonneg n, hd]
  · intro m hm hhi hgain
    have hcap : d^2/h m ≤ 16*h m := by
      apply (div_le_iff₀ (hp m)).mpr
      nlinarith only [pow_le_pow_left₀ hd hhi 2]
    have A := tri (s (m+1)) (s n) (s m)
    have B := tri (s n) (s 0) (s m)
    rw [abs_sub_comm (s (m+1)) (s n)] at A
    rw [abs_sub_comm (s 0) (s m)] at B
    linarith only [A, B, hgain, tail (m+1) n hm, debt m, prefix m, hcap, nonneg n, hhi]

end BoxBinary
```

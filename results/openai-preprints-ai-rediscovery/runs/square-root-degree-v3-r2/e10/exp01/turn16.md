```lean
-- A supporting plane for the reverse-pairing cost. The two integers
-- are chosen separately for the positive and negative output classes.
private def pairPlane (k l : ℤ) (mu A : ℝ) : ℝ :=
  ((k : ℝ) - l)*A -
    ((k : ℝ)*(k+1)*(1+mu) + (l : ℝ)*(l+1)*(1-mu))/2

theorem pair_cost_integer_plane {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (hf : IsBoolean f) (R : α → ℤ)
    (hzero : average (fun x => (R x : ℝ)) = 0)
    (k l : ℤ) :
    pairPlane k l (average f) (average (fun x => f x * (R x : ℝ))) ≤
      average (fun x => (R x : ℝ)^2) := by
  let c : ℝ := ((k : ℝ)*(k+1) + (l : ℝ)*(l+1))/2
  let e : ℝ := ((k : ℝ)*(k+1) - (l : ℝ)*(l+1))/2
  let g (x : α) : ℝ := ((k : ℝ)-l)*(f x * (R x : ℝ)) +
    ((k : ℝ)+l+1)*(R x : ℝ) - c - e * f x
  have intlb (j a : ℤ) : (2*(j : ℝ)+1)*(a : ℝ)-(j : ℝ)*(j+1) ≤ (a : ℝ)^2 := by
    have hn : 0 ≤ (a-j)*(a-j-1) := by
      by_cases h : a ≤ j
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have h' : (2*j+1)*a-j*(j+1) ≤ a^2 := by nlinarith only [hn]
    exact_mod_cast h'
  have pt (x : α) : g x ≤ (R x : ℝ)^2 := by
    dsimp only [g,c,e]
    rcases hf x with h | h
    · rw [h]; nlinarith only [intlb l (R x)]
    · rw [h]; nlinarith only [intlb k (R x)]
  have hav : average g ≤ average (fun x => (R x : ℝ)^2) := by
    unfold average
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => pt x) (by positivity)
  have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
  have hmean : average g =
      ((k : ℝ)-l)*average (fun x => f x * (R x : ℝ)) +
      ((k : ℝ)+l+1)*average (fun x => (R x : ℝ)) - c - e*average f := by
    simp only [g,average,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp [hc] <;> ring
  rw [hmean,hzero] at hav
  dsimp only [pairPlane,c,e] at *
  linarith only [hav]

-- Apply the same plane to every child, so signed singleton contributions
-- sum to A even when some contributions are negative. I can omit dummy
-- coordinates (their actual drops are nonpositive).
theorem pair_deficit_plane_bound {ι : Type*} (I : Finset ι) (k l : ℤ)
    (B mu A : ℝ) (a : ι → ℝ) (C u v : ι → Bool → ℝ)
    (hs : ∑ i ∈ I, a i = A)
    (hu : ∀ i ∈ I, (u i false + u i true)/2 = mu)
    (hv : ∀ i ∈ I, (v i false + v i true)/2 = A - a i)
    (hl : ∀ i ∈ I, ∀ b, pairPlane k l (u i b) (v i b) ≤ C i b) :
    (∑ i ∈ I, (B - (C i false + C i true)/2)) ≤
      (I.card : ℝ)*(B - pairPlane k l mu A) + ((k : ℝ)-l)*A := by
  have loc (i : ι) (hi : i ∈ I) :
      B - (C i false + C i true)/2 ≤ B - pairPlane k l mu A + ((k : ℝ)-l)*a i := by
    have he : (pairPlane k l (u i false) (v i false) +
          pairPlane k l (u i true) (v i true))/2 =
        pairPlane k l mu A - ((k : ℝ)-l)*a i := by
      calc
        _ = pairPlane k l ((u i false+u i true)/2) ((v i false+v i true)/2) := by
          unfold pairPlane; ring
        _ = _ := by rw [hu i hi,hv i hi]; unfold pairPlane; ring
    linarith only [he,hl i hi false,hl i hi true]
  have h := Finset.sum_le_sum loc
  simpa only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,hs] using h
```

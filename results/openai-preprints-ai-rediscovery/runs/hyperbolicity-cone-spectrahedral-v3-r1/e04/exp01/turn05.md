```lean
open scoped BigOperators
open Matrix

def er_cut {ι : Type} [DecidableEq ι] (i j : ι) (t u v : ℝ) : ι → ℝ :=
  fun k => t - (if k = i then u else 0) - (if k = j then v else 0)

def er_slice {ι : Type} [DecidableEq ι] (p : MvPolynomial ι ℝ)
    (i j : ι) (k : ℕ) (a b c : ℝ) : Prop :=
  ∀ (t u v : ℝ) (s : ℂ),
    Polynomial.aeval s (linePolynomial p (fun _ => 1) (er_cut i j t u v)) =
      (s - (t : ℂ)) ^ k * ((s - (t : ℂ))^2 +
        ((a*u+b*v : ℝ) : ℂ)*(s - (t : ℂ)) + ((c*u*v : ℝ) : ℂ))

theorem er_cut_sum {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    (A : ι → Matrix m m ℝ) (hI : ∑ l, A l = 1) (i j : ι) (t u v : ℝ) :
    (∑ l, er_cut i j t u v l • A l) = t • 1 - u • A i - v • A j := by
  have H (i : ι) (u : ℝ) : (∑ l : ι, (if l = i then u else 0) • A l) = u • A i := by
    rw [Finset.sum_eq_single i] <;> simp_all
  simp only [er_cut, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hI, H]

theorem er_slice_boundary {ι : Type} [DecidableEq ι] {p : MvPolynomial ι ℝ}
    {i j : ι} {k : ℕ} {a b c : ℝ} (h : er_slice p i j k a b c)
    {t u v : ℝ} (ht : 0 ≤ t) (hle : a*u+b*v ≤ 2*t)
    (he : t^2-(a*u+b*v)*t+c*u*v=0) :
    er_cut i j t u v ∈ hyperbolicityCone p (fun _ => 1) := by
  intro s hs
  rw [h] at hs
  have hc : (t : ℂ)^2 - ((a*u+b*v : ℝ) : ℂ)*(t : ℂ) + ((c*u*v : ℝ) : ℂ) = 0 := by
    exact_mod_cast he
  have hfac : (s - (t : ℂ))^2 + ((a*u+b*v : ℝ) : ℂ)*(s-(t : ℂ)) +
      ((c*u*v : ℝ) : ℂ) = s*(s - ((2*t-(a*u+b*v) : ℝ) : ℂ)) := by
    push_cast at hc ⊢
    linear_combination hc
  rw [hfac] at hs
  rcases mul_eq_zero.mp hs with hh | hh
  · have hh' : s - (t : ℂ) = 0 := by
      by_contra hn
      exact pow_ne_zero _ hn hh
    rw [sub_eq_zero.mp hh']
    simpa using ht
  · rcases mul_eq_zero.mp hh with hh | hh
    · simp [hh]
    · rw [sub_eq_zero.mp hh]
      simpa using sub_nonneg.mpr hle

theorem er_slice_axis {ι : Type} [DecidableEq ι] {p : MvPolynomial ι ℝ}
    {i j : ι} {k : ℕ} {a b c : ℝ} (h : er_slice p i j k a b c)
    {t : ℝ} (ht : er_cut i j t 1 0 ∈ hyperbolicityCone p (fun _ => 1)) :
    a ≤ t := by
  have hz : Polynomial.aeval ((t-a : ℝ) : ℂ)
      (linePolynomial p (fun _ => 1) (er_cut i j t 1 0)) = 0 := by
    rw [h]
    push_cast
    ring
  simpa using (ht _ hz).2

noncomputable def er_graph : MvPolynomial (Fin 4) ℝ :=
  let X := fun i : Fin 4 => (MvPolynomial.X i : MvPolynomial (Fin 4) ℝ)
  MvPolynomial.C (1/4 : ℝ) *
    (X 0 * X 1 * X 2 + X 0 * X 1 * X 3 + X 0 * X 2 * X 3 + X 1 * X 2 * X 3)

set_option maxHeartbeats 1500000 in
theorem er_graph_slice (i j : Fin 4) (hij : i ≠ j) :
    er_slice er_graph i j 1 (3/4) (3/4) (1/2) := by
  intro t u v s
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    norm_num [er_graph, linePolynomial, er_cut, Fin.ext_iff] <;> ring
```

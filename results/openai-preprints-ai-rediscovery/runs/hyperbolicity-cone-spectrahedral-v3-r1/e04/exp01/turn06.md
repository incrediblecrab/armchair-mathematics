```lean
open scoped BigOperators
open Matrix

def er_cut {ι : Type} [DecidableEq ι] (i j : ι) (t u v : ℝ) : ι → ℝ :=
  fun l => t - (if l = i then u else 0) - (if l = j then v else 0)

def er_slice {ι : Type} [DecidableEq ι] (p : MvPolynomial ι ℝ)
    (i j : ι) (k : ℕ) (a b c : ℝ) : Prop :=
  ∀ (t u v : ℝ) (s : ℂ),
    Polynomial.aeval s (linePolynomial p (fun _ => 1) (er_cut i j t u v)) =
      (s - (t : ℂ)) ^ k * ((s - (t : ℂ))^2 +
        ((a*u+b*v : ℝ) : ℂ)*(s - (t : ℂ)) + ((c*u*v : ℝ) : ℂ))

theorem er_eval_line {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (s : ℂ) :
    Polynomial.aeval s (linePolynomial p e x) =
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => (e i : ℂ)*s - x i) p := by
  change (Polynomial.aeval s).toRingHom ((MvPolynomial.eval₂Hom _ _) p) =
    (MvPolynomial.eval₂Hom _ _) p
  rw [MvPolynomial.map_eval₂Hom]
  apply congrArg (fun h : MvPolynomial ι ℝ →+* ℂ => h p)
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro l
    simp

noncomputable def er_graph : MvPolynomial (Fin 4) ℝ :=
  let X := fun i : Fin 4 => (MvPolynomial.X i : MvPolynomial (Fin 4) ℝ)
  MvPolynomial.C (1/4 : ℝ) *
    (X 0 * X 1 * X 2 + X 0 * X 1 * X 3 + X 0 * X 2 * X 3 + X 1 * X 2 * X 3)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem er_graph_slice (i j : Fin 4) (hij : i ≠ j) :
    er_slice er_graph i j 1 (3/4) (3/4) (1/2) := by
  intro t u v s
  rw [er_eval_line]
  simp only [er_graph, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_add, er_cut]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    simp (config := {decide := true}) only [ite_true, ite_false]
    push_cast
    norm_num <;> ring

theorem er_prod_one {ι : Type} [DecidableEq ι] (S : Finset ι) (i : ι)
    (h u : ℂ) (n : ℕ) (hc : S.card = n+1) :
    (∏ l ∈ S, (h + if l=i then u else 0)) = h^n*(h + if i∈S then u else 0) := by
  by_cases hi : i ∈ S
  · rw [← Finset.mul_prod_erase S _ hi]
    have he : (∏ l ∈ S.erase i, (h + if l=i then u else 0)) = h^n := by
      calc _ = ∏ _l ∈ S.erase i, h := Finset.prod_congr rfl fun l hl => by
             simp [(Finset.mem_erase.mp hl).1]
           _ = _ := by simp [Finset.card_erase_of_mem hi, hc]
    simp [he, hi, mul_comm]
  · have he : (∏ l ∈ S, (h + if l=i then u else 0)) = ∏ _l ∈ S, h :=
      Finset.prod_congr rfl fun l hl => by
        have hn : l ≠ i := fun hli => hi (hli ▸ hl)
        simp [hn]
    simp [he, hi, hc, pow_succ]

theorem er_prod_two {ι : Type} [DecidableEq ι] (S : Finset ι) (i j : ι) (hij : i ≠ j)
    (h u v : ℂ) (k : ℕ) (hc : S.card = k+2) :
    (∏ l ∈ S, (h + (if l=i then u else 0) + (if l=j then v else 0))) =
      h^k*(h + if i∈S then u else 0)*(h + if j∈S then v else 0) := by
  by_cases hi : i ∈ S
  · rw [← Finset.mul_prod_erase S _ hi]
    have he : (∏ l ∈ S.erase i, (h + (if l=i then u else 0) + (if l=j then v else 0))) =
        ∏ l ∈ S.erase i, (h + if l=j then v else 0) :=
      Finset.prod_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]
    rw [he, er_prod_one _ j h v k (by simp [Finset.card_erase_of_mem hi, hc])]
    simp [hi, hij, Ne.symm hij]
    <;> ring
  · have he : (∏ l ∈ S, (h + (if l=i then u else 0) + (if l=j then v else 0))) =
        ∏ l ∈ S, (h + if l=j then v else 0) :=
      Finset.prod_congr rfl fun l hl => by
        have hn : l ≠ i := fun hli => hi (hli ▸ hl)
        simp [hn]
    rw [he, er_prod_one _ j h v (k+1) hc]
    simp [hi, pow_succ]

noncomputable def er_family {ι : Type} (D : Finset (Finset ι)) (w : Finset ι → ℝ) :
    MvPolynomial ι ℝ :=
  ∑ S ∈ D, MvPolynomial.C (w S) * ∏ l ∈ S, MvPolynomial.X l

theorem er_family_slice {ι : Type} [DecidableEq ι] (D : Finset (Finset ι)) (w : Finset ι → ℝ)
    (k : ℕ) (hk : ∀ S ∈ D, S.card = k+2) (hw : ∑ S ∈ D, w S = 1)
    (i j : ι) (hij : i ≠ j) :
    er_slice (er_family D w) i j k
      (∑ S ∈ D, if i ∈ S then w S else 0)
      (∑ S ∈ D, if j ∈ S then w S else 0)
      (∑ S ∈ D, if i ∈ S ∧ j ∈ S then w S else 0) := by
  intro t u v s
  let h := s - (t : ℂ)
  have he (l : ι) : (↑(1 : ℝ) : ℂ)*s - (er_cut i j t u v l : ℂ) =
      h + (if l=i then (u : ℂ) else 0) + (if l=j then (v : ℂ) else 0) := by
    simp only [er_cut, Complex.ofReal_sub, Complex.ofReal_one, one_mul, h]
    split_ifs <;> push_cast <;> ring
  rw [er_eval_line]
  change (MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) _) (er_family D w) = _
  simp only [er_family, map_sum, map_mul, map_prod, MvPolynomial.eval₂Hom_X,
    MvPolynomial.eval₂Hom_C, he, Complex.algebraMap_eq_ofReal]
  change _ = h^k*(h^2 + _*h + _)
  have hc : ∑ S ∈ D, (w S : ℂ) = 1 := by exact_mod_cast hw
  push_cast
  conv_rhs => rw [← one_mul (h^2), ← hc]
  simp only [add_mul, Finset.sum_mul, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  rw [er_prod_two S i j hij h u v k (hk S hS)]
  by_cases hi : i∈S <;> by_cases hj : j∈S <;> simp [hi, hj] <;> ring

#check Finset.exists_max_image
#check Matrix.rank_diagonal
#check MvPolynomial.as_sum
#check MvPolynomial.IsHomogeneous
#check MvPolynomial.isHomogeneous_iff_totalDegree
#check MvPolynomial.monomial_eq
#check Finsupp.card_support_le_sum
```

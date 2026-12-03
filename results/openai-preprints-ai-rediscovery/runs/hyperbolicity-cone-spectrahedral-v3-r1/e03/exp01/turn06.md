```lean
open Polynomial
open scoped BigOperators

example {i k n m : ℕ} (hj : (i,k) ∈ Finset.HasAntidiagonal.antidiagonal (n+m)) :
    i + k = n + m := by simpa using hj

theorem hp_support_degree {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (h : p.IsHomogeneous d) (m : ι →₀ ℕ) (hm : m ∈ p.support) :
    ∑ i ∈ m.support, m i = d := by
  first
  | simpa [Finsupp.weight_apply, Finsupp.sum] using h m hm
  | simpa [Finsupp.weight_apply, Finsupp.sum] using h m (MvPolynomial.mem_support_iff.mp hm)
  | exact (Finsupp.degree_apply m).symm.trans (h m hm)
  | exact?

noncomputable def hpAffine {ι : Type} (p : MvPolynomial ι ℝ) (a b : ι → ℂ) :
    Polynomial ℂ :=
  MvPolynomial.eval₂ (Polynomial.C.comp Complex.ofRealHom)
    (fun i => Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)) p

theorem hpAffine_eval {ι : Type} (p : MvPolynomial ι ℝ) (a b : ι → ℂ) (z : ℂ) :
    (hpAffine p a b).eval z =
      MvPolynomial.eval₂ Complex.ofRealHom (fun i => a i * z + b i) p := by
  classical
  unfold hpAffine
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  change Polynomial.evalRingHom z _ = _
  simp

theorem hp_line_eval {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (z : ℂ) :
    Polynomial.aeval z (linePolynomial p e x) =
      MvPolynomial.eval₂ Complex.ofRealHom (fun i => (e i : ℂ) * z - (x i : ℂ)) p := by
  classical
  unfold linePolynomial
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  simp

theorem hp_eval_real {ι : Type} (p : MvPolynomial ι ℝ) (a : ι → ℝ) :
    MvPolynomial.eval₂ Complex.ofRealHom (fun i => (a i : ℂ)) p =
      (MvPolynomial.eval a p : ℂ) := by
  classical
  change _ = Complex.ofRealHom (MvPolynomial.eval₂ (RingHom.id _) a p)
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  simp

theorem hp_cont_eval₂ {U ι : Type} [TopologicalSpace U] (p : MvPolynomial ι ℝ)
    (a : U → ι → ℂ) (ha : ∀ i, Continuous fun u => a u i) :
    Continuous fun u => MvPolynomial.eval₂ Complex.ofRealHom (a u) p := by
  simp only [MvPolynomial.eval₂_eq]
  fun_prop

theorem hp_cont_coeff {U ι : Type} [TopologicalSpace U] (p : MvPolynomial ι ℝ)
    (a b : U → ι → ℂ) (ha : ∀ i, Continuous fun u => a u i)
    (hb : ∀ i, Continuous fun u => b u i) (n : ℕ) :
    Continuous fun u => (hpAffine p (a u) (b u)).coeff n := by
  classical
  induction p using MvPolynomial.induction_on generalizing n with
  | C r => simp [hpAffine, continuous_const]
  | add p q ih jh =>
    simpa [hpAffine, MvPolynomial.eval₂_add] using (ih n).add (jh n)
  | mul_X p i ih =>
    simp only [hpAffine, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.coeff_mul]
    apply continuous_finsetSum
    intro j _
    apply Continuous.mul (ih j.1)
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C]
    split_ifs <;> fun_prop

#check MvPolynomial.eval₂_eq_eval_map
#check MvPolynomial.IsHomogeneous.eval_smul
#check Polynomial.evalRingHom
#check Metric.eventually_nhds_iff
#check isOpen_ne_fun
#check Continuous.exists_forall_ge
#check isCompact_univ
#check ContinuousOn.exists_isMaxOn
```

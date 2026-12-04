```lean
open MvPolynomial

/-
A quotient-side obstruction makes the proposed screen potentially conclusive
about its own limitations. If m is a full-support exposed exponent, the form
x^(m-1) dx_1 ∧ ... ∧ dx_n / F has nonzero integral on a dominating product
torus. But if V(F) is an affine space, Alexander duality gives H_n of its
complement equal to zero for n ≥ 2. Thus no quotient-certified hit is possible.
Here is the algebraic extremal-coefficient calculation behind a characteristic-p
version of the same residue test; it allows signed exposing weights.
-/

private inductive FaceTail {ι K : Type*} [CommSemiring K]
    (w : (ι →₀ ℕ) →+ ℤ) (u : ι →₀ ℕ) : MvPolynomial ι K → Prop
  | zero : FaceTail w u 0
  | term (d : ι →₀ ℕ) (a : K) (hd : w d < w u) : FaceTail w u (monomial d a)
  | add {f g} : FaceTail w u f → FaceTail w u g → FaceTail w u (f + g)

private theorem faceTail_coeff {ι K : Type*} [CommSemiring K]
    {w : (ι →₀ ℕ) →+ ℤ} {u : ι →₀ ℕ} {f : MvPolynomial ι K}
    (h : FaceTail w u f) : f.coeff u = 0 := by
  classical
  induction h with
  | zero => simp
  | term d a hd =>
    have hn : d ≠ u := fun he => (ne_of_lt hd) (congrArg w he)
    simp [MvPolynomial.coeff_monomial, hn, Ne.symm hn]
  | add ha hb ia ib => simp [ia, ib]

private theorem faceTail_mul_mono {ι K : Type*} [CommSemiring K]
    {w : (ι →₀ ℕ) →+ ℤ} {u v d : ι →₀ ℕ} {f : MvPolynomial ι K}
    (hf : FaceTail w u f) (a : K) (hd : w d ≤ w v) :
    FaceTail w (u + v) (f * monomial d a) := by
  induction hf with
  | zero => rw [zero_mul]; exact .zero
  | term e b he =>
    rw [MvPolynomial.monomial_mul]
    exact .term _ _ (by simpa only [map_add] using add_lt_add_of_lt_of_le he hd)
  | add ha hb ia ib =>
    rw [add_mul]
    exact .add ia ib

private theorem faceTail_mul_tail {ι K : Type*} [CommSemiring K]
    {w : (ι →₀ ℕ) →+ ℤ} {u v : ι →₀ ℕ} {f g : MvPolynomial ι K}
    (hf : FaceTail w u f) (hg : FaceTail w v g) : FaceTail w (u + v) (f * g) := by
  induction hg with
  | zero => rw [mul_zero]; exact .zero
  | term e b he => exact faceTail_mul_mono hf b he.le
  | add ha hb ia ib => rw [mul_add]; exact .add ia ib

theorem exposed_power_coeff {ι K : Type*} [CommSemiring K]
    (F : MvPolynomial ι K) (w : (ι →₀ ℕ) →+ ℤ) (m : ι →₀ ℕ)
    (hm : m ∈ F.support) (hexp : ∀ d ∈ F.support, d ≠ m → w d < w m) (k : ℕ) :
    (F^k).coeff (k • m) = (F.coeff m)^k := by
  classical
  let T := ∑ d ∈ F.support.erase m, monomial d (F.coeff d)
  have build (s : Finset (ι →₀ ℕ)) (hs : ∀ d ∈ s, w d < w m) :
      FaceTail w m (∑ d ∈ s, monomial d (F.coeff d)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact .zero
    | @insert d s hd ih =>
      rw [Finset.sum_insert hd]
      exact .add (.term _ _ (hs d (Finset.mem_insert_self _ _)))
        (ih fun e he => hs e (Finset.mem_insert_of_mem he))
  have hT : FaceTail w m T := build _ fun d hd =>
    hexp d (Finset.mem_erase.mp hd).2 (Finset.mem_erase.mp hd).1
  let M := monomial m (F.coeff m)
  have hsplit : F = M + T := F.as_sum.trans
    (Finset.add_sum_erase F.support (fun d => monomial d (F.coeff d)) hm).symm
  have data (s : ℕ) : ∃ L : MvPolynomial ι K, FaceTail w (s • m) L ∧
      F^s = monomial (s • m) ((F.coeff m)^s) + L := by
    induction s with
    | zero => exact ⟨0, .zero, by simp⟩
    | succ s ih =>
      obtain ⟨L, hL, hE⟩ := ih
      let N := monomial (s • m) ((F.coeff m)^s)
      have h₁ : FaceTail w (s • m + m) (L*M) :=
        faceTail_mul_mono hL _ le_rfl
      have h₂ : FaceTail w (s • m + m) (T*N) := by
        simpa only [add_comm m (s • m)] using
          (faceTail_mul_mono (d := s • m) (v := s • m) hT ((F.coeff m)^s) le_rfl)
      refine ⟨L*M + T*N + L*T, ?_, ?_⟩
      · rw [succ_nsmul]
        exact .add (.add h₁ h₂) (faceTail_mul_tail hL hT)
      · have hprod : N*M = monomial ((s+1) • m) ((F.coeff m)^(s+1)) := by
          simp only [N, M, MvPolynomial.monomial_mul, succ_nsmul, pow_succ]
        rw [pow_succ F, ← hprod]
        calc
          F^s * F = (N+L)*(M+T) := congrArg₂ (· * ·) hE hsplit
          _ = _ := by ring
  obtain ⟨L, hL, hE⟩ := data k
  rw [hE, MvPolynomial.coeff_add, faceTail_coeff hL, add_zero]
  simp [MvPolynomial.coeff_monomial]

#check MvPolynomial.coeff_pderiv
#check MvPolynomial.coeff_sum
#check MvPolynomial.coeff_monomial_mul
#check MvPolynomial.coeff_mul_monomial
```

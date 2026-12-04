```lean
open MvPolynomial

inductive SEWeight {n : ℕ} (w : Fin n → ℕ) : ℕ → MvPolynomial (Fin n) ℂ → Prop
  | coeff (a : ℂ) : SEWeight w 0 (C a)
  | gen (j : Fin n) : SEWeight w (w j) (X j)
  | add {d p q} : SEWeight w d p → SEWeight w d q → SEWeight w d (p+q)
  | mul {d e p q} : SEWeight w d p → SEWeight w e q → SEWeight w (d+e) (p*q)
  | weaken {d e p} : SEWeight w d p → d ≤ e → SEWeight w e p

noncomputable def seLower {n : ℕ} (w : Fin n → ℕ) (W : ℕ) :
    Subalgebra ℂ (MvPolynomial (Fin n) ℂ) :=
  Algebra.adjoin ℂ (X '' {j | w j < W})

private theorem se_weight_zero_scalar {n d : ℕ} {w : Fin n → ℕ} (hw : ∀ j, 0 < w j)
    {p : MvPolynomial (Fin n) ℂ} (h : SEWeight w d p) (hz : d = 0) : ∃ c : ℂ, p = C c := by
  induction h with
  | coeff c => exact ⟨c, rfl⟩
  | gen j => exact ((hw j).ne' hz).elim
  | add _ _ hp hq =>
    obtain ⟨c, rfl⟩ := hp hz
    obtain ⟨a, rfl⟩ := hq hz
    exact ⟨c+a, (map_add _ _ _).symm⟩
  | mul _ _ hp hq =>
    obtain ⟨c, rfl⟩ := hp (by omega)
    obtain ⟨a, rfl⟩ := hq (by omega)
    exact ⟨c*a, (map_mul _ _ _).symm⟩
  | weaken _ h ih => exact ih (by omega)

private theorem se_weight_mem_lower {n d W : ℕ} {w : Fin n → ℕ}
    {p : MvPolynomial (Fin n) ℂ} (h : SEWeight w d p) (hd : d < W) : p ∈ seLower w W := by
  induction h with
  | coeff c => exact (seLower w W).algebraMap_mem c
  | gen j => exact Algebra.subset_adjoin ⟨j, hd, rfl⟩
  | add _ _ hp hq => exact (seLower w W).add_mem (hp hd) (hq hd)
  | mul _ _ hp hq => exact (seLower w W).mul_mem (hp (by omega)) (hq (by omega))
  | weaken _ h ih => exact ih (h.trans_lt hd)

theorem se_weight_top_linear {n d W : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) (hW : 0 < W)
    {p : MvPolynomial (Fin n) ℂ} (h : SEWeight w d p) (hd : d ≤ W) :
    ∃ (a : {j : Fin n // w j = W} → ℂ) (q : MvPolynomial (Fin n) ℂ),
      q ∈ seLower w W ∧ p = q + ∑ j, a j • X j.val := by
  classical
  let R := MvPolynomial (Fin n) ℂ
  let J := {j : Fin n // w j = W}
  let U := seLower w W
  let E (a : J → ℂ) : R := ∑ j, a j • X j.val
  have Eadd (a b : J → ℂ) : E (a+b) = E a + E b := by
    simp [E, add_smul, Finset.sum_add_distrib]
  have Esmul (c : ℂ) (a : J → ℂ) : E (c • a) = c • E a := by
    simp [E, Finset.smul_sum, smul_smul]
  let M : Submodule ℂ R :=
    { carrier := {f | ∃ (a : J → ℂ) (q : R), q ∈ U ∧ f = q + E a}
      zero_mem' := ⟨0, 0, U.zero_mem, by simp [E]⟩
      add_mem' := by
        rintro f g ⟨a,q,hq,rfl⟩ ⟨b,r,hr,rfl⟩
        exact ⟨a+b, q+r, U.add_mem hq hr, by rw [Eadd]; abel⟩
      smul_mem' := by
        rintro c f ⟨a,q,hq,rfl⟩
        exact ⟨c • a, c • q, U.toSubmodule.smul_mem c hq, by rw [Esmul, smul_add]⟩ }
  have lower {f : R} (hf : f ∈ U) : f ∈ M := ⟨0, f, hf, by simp [E]⟩
  change p ∈ M
  induction h with
  | coeff c => exact lower (U.algebraMap_mem c)
  | gen j =>
    by_cases hj : w j = W
    · let u : J := ⟨j,hj⟩
      let a : J → ℂ := fun t => if t = u then 1 else 0
      have ha : E a = X j := by
        change (∑ t : J, a t • (X t.val : R)) = X j
        rw [Finset.sum_eq_single u]
        · simp [a,u]
        · intro t _ ht
          simp [a, ht]
        · simp
      exact ⟨a, 0, U.zero_mem, by rw [ha, zero_add]⟩
    · exact lower (Algebra.subset_adjoin ⟨j, lt_of_le_of_ne hd hj, rfl⟩)
  | add _ _ hp hq => exact M.add_mem (hp hd) (hq hd)
  | @mul d e p q wp wq hp hq =>
    by_cases hd0 : d = 0
    · obtain ⟨c, he⟩ := se_weight_zero_scalar hw wp hd0
      rw [he]
      exact M.smul_mem c (hq (by omega))
    by_cases he0 : e = 0
    · obtain ⟨c, he⟩ := se_weight_zero_scalar hw wq he0
      rw [he, mul_comm]
      exact M.smul_mem c (hp (by omega))
    exact lower (U.mul_mem (se_weight_mem_lower wp (by omega)) (se_weight_mem_lower wq (by omega)))
  | weaken _ h ih => exact ih (h.trans hd)
```

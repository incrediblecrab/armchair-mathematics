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

theorem se_weight_top_linear {n d W : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 0 < w i)
    {p : MvPolynomial (Fin n) ℂ} (h : SEWeight w d p) (hd : d ≤ W) :
    ∃ (a : {j : Fin n // w j = W} → ℂ) (q : MvPolynomial (Fin n) ℂ),
      q ∈ seLower w W ∧ p = q + ∑ j, a j • X j.val := by
  classical
  let J := {j : Fin n // w j = W}
  let U := seLower w W
  let E (a : J → ℂ) : MvPolynomial (Fin n) ℂ := ∑ j, a j • X j.val
  have Eadd (a b : J → ℂ) : E (a+b) = E a + E b := by
    simp [E, add_smul, Finset.sum_add_distrib]
  have Esmul (c : ℂ) (a : J → ℂ) : E (c • a) = c • E a := by
    simp [E, Finset.smul_sum, smul_smul]
  let M : Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
    { carrier := {f | ∃ (a : J → ℂ) (q : MvPolynomial (Fin n) ℂ), q ∈ U ∧ f = q + E a}
      zero_mem' := ⟨0, 0, U.zero_mem, by simp [E]⟩
      add_mem' := by
        rintro f g ⟨a,q,hq,rfl⟩ ⟨b,r,hr,rfl⟩
        exact ⟨a+b, q+r, U.add_mem hq hr, by rw [Eadd]; abel⟩
      smul_mem' := by
        rintro c f ⟨a,q,hq,rfl⟩
        exact ⟨c • a, c • q, U.toSubmodule.smul_mem c hq, by rw [Esmul, smul_add]⟩ }
  have lower {f : MvPolynomial (Fin n) ℂ} (hf : f ∈ U) : f ∈ M :=
    ⟨0, f, hf, by simp [E]⟩
  have scalar_mul (c : ℂ) (f : MvPolynomial (Fin n) ℂ) : c • f = C c * f := by
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  change p ∈ M
  induction h with
  | coeff c => exact lower (U.algebraMap_mem c)
  | gen j =>
    by_cases hj : w j = W
    · let u : J := ⟨j,hj⟩
      let a : J → ℂ := fun t => if t = u then 1 else 0
      have ha : E a = X j := by
        change (∑ t : J, a t • (X t.val : MvPolynomial (Fin n) ℂ)) = X j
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
      rw [he, ← scalar_mul]
      exact M.smul_mem c (hq (by omega))
    by_cases he0 : e = 0
    · obtain ⟨c, he⟩ := se_weight_zero_scalar hw wq he0
      rw [he, mul_comm, ← scalar_mul]
      exact M.smul_mem c (hp (by omega))
    exact lower (U.mul_mem (se_weight_mem_lower wp (by omega)) (se_weight_mem_lower wq (by omega)))
  | weaken _ h ih => exact ih (h.trans hd)

private theorem se_linear_off_coordinate {n : ℕ} (i : Fin n) (a : ℂ) (ha : a ≠ 0)
    (q : MvPolynomial (Fin n) ℂ) (hq : q ∈ Algebra.adjoin ℂ (X '' {j | j ≠ i})) :
    IsCoordinate n (q + a • X i) := by
  classical
  let R := MvPolynomial (Fin n) ℂ
  let G : R := q + a • X i
  let f : R →ₐ[ℂ] R := aeval (fun j => if j = i then G else X j)
  have fx (j : Fin n) : f (X j) = if j = i then G else X j := aeval_X _ _
  have fi : f (X i) = G := (fx i).trans (if_pos rfl)
  have other (j : Fin n) (hj : j ≠ i) : X j ∈ f.range := ⟨_, (fx j).trans (if_neg hj)⟩
  have le : Algebra.adjoin ℂ ((X (R := ℂ)) '' {j | j ≠ i}) ≤ f.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,hj,rfl⟩
    exact other j hj
  have hG : G ∈ f.range := ⟨_, fi⟩
  have hi : X i ∈ f.range := by
    have hm : a⁻¹ • (G - q) ∈ f.range :=
      f.range.toSubmodule.smul_mem _ (f.range.sub_mem hG (le hq))
    have he : G - q = a • X i := by dsimp only [G]; abel
    rwa [he, smul_smul, inv_mul_cancel₀ ha, one_smul] at hm
  have allX (j : Fin n) : X j ∈ f.range := by
    by_cases hj : j = i
    · exact hj ▸ hi
    · exact other j hj
  have hs : Function.Surjective f := by
    intro r
    change r ∈ f.range
    induction r using MvPolynomial.induction_on with
    | C a => exact f.range.algebraMap_mem a
    | add p q hp hq => exact f.range.add_mem hp hq
    | mul_X p j hp => exact f.range.mul_mem hp (allX j)
  exact ⟨AlgEquiv.ofBijective f ⟨Problem.pencil_hopfian f.toRingHom hs, hs⟩, i, fi⟩

theorem se_weight_lower_or_coordinate {n W : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 0 < w i)
    {p : MvPolynomial (Fin n) ℂ} (hp : SEWeight w W p) :
    p ∈ seLower w W ∨ IsCoordinate n p := by
  classical
  let R := MvPolynomial (Fin n) ℂ
  let J := {j : Fin n // w j = W}
  obtain ⟨a,q,hq,he⟩ := se_weight_top_linear hw hp (le_refl W)
  by_cases hn : ∃ t : J, a t ≠ 0
  · right
    obtain ⟨t, ht⟩ := hn
    let U : Subalgebra ℂ R := Algebra.adjoin ℂ (X '' {j | j ≠ t.val})
    have other (j : Fin n) (hj : j ≠ t.val) : (X j : R) ∈ U :=
      Algebra.subset_adjoin ⟨j,hj,rfl⟩
    have incl : seLower w W ≤ U := by
      apply Algebra.adjoin_le
      rintro _ ⟨j,hj,rfl⟩
      apply other
      intro h
      change w j < W at hj
      exact (ne_of_lt hj) (h ▸ t.property)
    let r : R := q + ∑ j ∈ Finset.univ.erase t, a j • X j.val
    have hr : r ∈ U := by
      apply U.add_mem (incl hq)
      exact U.toSubmodule.sum_mem fun j hj => U.toSubmodule.smul_mem _ (other j.val
        (fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)))
    have eq : p = r + a t • X t.val := by
      have hs := Finset.add_sum_erase Finset.univ (fun j : J => a j • (X j.val : R))
        (Finset.mem_univ t)
      rw [he, ← hs]
      dsimp only [r]
      abel
    rw [eq]
    exact se_linear_off_coordinate t.val _ ht _ hr
  · left
    have ha (j : J) : a j = 0 := by
      by_contra h
      exact hn ⟨j,h⟩
    simpa only [he, ha, zero_smul, Finset.sum_const_zero, add_zero] using hq

theorem se_weighted_eigencoordinates_generate {n : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (D : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ))
    (hspan : ∀ i, X i ∈ Submodule.span ℂ
      {z : MvPolynomial (Fin n) ℂ | SEWeight w (w i) z ∧ ∃ a : ℂ, D z = a • z}) :
    Algebra.adjoin ℂ {z : MvPolynomial (Fin n) ℂ | IsCoordinate n z ∧ ∃ a : ℂ, D z = a • z} = ⊤ := by
  let S := Algebra.adjoin ℂ {z : MvPolynomial (Fin n) ℂ | IsCoordinate n z ∧ ∃ a : ℂ, D z = a • z}
  have vars (d : ℕ) : ∀ i, w i = d → (X i : MvPolynomial (Fin n) ℂ) ∈ S := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi
      have incl : seLower w (w i) ≤ S := by
        apply Algebra.adjoin_le
        rintro _ ⟨j,hj,rfl⟩
        exact ih (w j) (hi ▸ (show w j < w i from hj)) j rfl
      have le : Submodule.span ℂ {z : MvPolynomial (Fin n) ℂ |
          SEWeight w (w i) z ∧ ∃ a : ℂ, D z = a • z} ≤ S.toSubmodule := by
        apply Submodule.span_le.mpr
        intro z hz
        rcases se_weight_lower_or_coordinate hw hz.1 with h | h
        · exact incl h
        · exact Algebra.subset_adjoin (show IsCoordinate n z ∧ ∃ a : ℂ, D z = a • z from ⟨h,hz.2⟩)
      exact le (hspan i)
  have allmem (p : MvPolynomial (Fin n) ℂ) : p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C a => exact S.algebraMap_mem a
    | add p q hp hq => exact S.add_mem hp hq
    | mul_X p i hp => exact S.mul_mem hp (vars _ i rfl)
  exact top_unique fun p _ => allmem p
```

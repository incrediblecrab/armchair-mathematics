```lean
open MvPolynomial

private theorem spare_fix_rename {ι κ : Type} (f : κ → ι)
    (T : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ)
    (hT : ∀ j, T (X (f j)) = X (f j)) (p : MvPolynomial κ ℂ) :
    T (rename f p) = rename f p := by
  have he : T.comp (rename f) = rename f := by
    apply MvPolynomial.algHom_ext
    intro j
    simpa only [AlgHom.comp_apply, rename_X] using hT j
  exact DFunLike.congr_fun he p

private theorem spare_shear {ι : Type} (fixed : ι → Prop)
    (u : ι → MvPolynomial ι ℂ) (hz : ∀ i, fixed i → u i = 0)
    (hu : ∀ (T : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ),
      (∀ j, fixed j → T (X j) = X j) → ∀ i, T (u i) = u i) :
    ∃ E : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ,
      ∀ i, E (X i) = X i + u i := by
  let F : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ := aeval fun i => X i + u i
  let G : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ := aeval fun i => X i - u i
  have hF (i : ι) : F (X i) = X i + u i := aeval_X _ _
  have hG (i : ι) : G (X i) = X i - u i := aeval_X _ _
  have hf := hu F (fun j hj => by rw [hF, hz j hj, add_zero])
  have hg := hu G (fun j hj => by rw [hG, hz j hj, sub_zero])
  refine ⟨AlgEquiv.ofAlgHom F G ?_ ?_, ?_⟩
  · apply MvPolynomial.algHom_ext
    intro i
    change F (G (X i)) = X i
    rw [hG, map_sub, hF, hf, add_sub_cancel_right]
  · apply MvPolynomial.algHom_ext
    intro i
    change G (F (X i)) = X i
    rw [hF, map_add, hG, hg, sub_add_cancel]
  · exact hF

/-- A unimodular linear row can be rectified using one spare variable `x`.
The remainder `h` may depend on `x`, with no degree bound. -/
theorem cancellation_of_unimodular_row_with_spare
    (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (J : Finset (Fin (n + 1))) (x : Fin (n + 1)) (hx : x ∉ J)
    (a b : Fin (n + 1) → MvPolynomial {i : Fin (n + 1) // i ≠ x ∧ i ∉ J} ℂ)
    (h : MvPolynomial {i : Fin (n + 1) // i ∉ J} ℂ)
    (hab : (∑ j ∈ J, a j * b j) = 1)
    (hs : e Polynomial.X = rename Subtype.val h +
      ∑ j ∈ J, rename Subtype.val (a j) * X j) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  classical
  let R := MvPolynomial (Fin (n + 1)) ℂ
  let c (j : Fin (n + 1)) : R := rename Subtype.val (a j)
  let d (j : Fin (n + 1)) : R := rename Subtype.val (b j)
  let H : R := rename Subtype.val h
  let L : R := ∑ j ∈ J, c j * X j
  change e Polynomial.X = H + L at hs
  have hcd : (∑ j ∈ J, c j * d j) = 1 := by
    let r : MvPolynomial {i : Fin (n + 1) // i ≠ x ∧ i ∉ J} ℂ →ₐ[ℂ] R :=
      rename Subtype.val
    simpa only [r, c, d, map_sum, map_mul, map_one] using congrArg r hab
  have fixedBase (T : R →ₐ[ℂ] R)
      (ht : ∀ i : Fin (n + 1), i ≠ x → i ∉ J → T (X i) = X i)
      (p : MvPolynomial {i : Fin (n + 1) // i ≠ x ∧ i ∉ J} ℂ) :
      T (rename Subtype.val p) = rename Subtype.val p := by
    apply spare_fix_rename
    intro k
    exact ht k.val k.property.1 k.property.2

  let u (i : Fin (n + 1)) : R := if i = x then L else 0
  obtain ⟨E, hE⟩ := spare_shear (fun i => i ≠ x) u
    (by intro i hi; simp [u, hi]) (by
      intro T hT i
      have hc (j : Fin (n + 1)) : T (c j) = c j :=
        fixedBase T (fun k hk _ => hT k hk) (a j)
      have hL : T L = L := by
        dsimp only [L]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjx : j ≠ x := by rintro rfl; exact hx hj
        rw [map_mul, hc, hT j hjx]
      by_cases hi : i = x <;> simp [u, hi, hL])

  let v (i : Fin (n + 1)) : R := if i ∈ J then d i * (H - X x) else 0
  obtain ⟨F, hF⟩ := spare_shear (fun i => i ∉ J) v
    (by intro i hi; simp [v, hi]) (by
      intro T hT i
      have hd : T (d i) = d i :=
        fixedBase T (fun k _ hk => hT k hk) (b i)
      have hH : T H = H :=
        spare_fix_rename Subtype.val T
          (fun k : {j : Fin (n + 1) // j ∉ J} => hT k.val k.property) h
      by_cases hi : i ∈ J <;> simp [v, hi, hd, hH, hT x hx])
  have hFoff (i : Fin (n + 1)) (hi : i ∉ J) : F (X i) = X i := by
    simp [hF, v, hi]
  have hFc (i : Fin (n + 1)) : F (c i) = c i :=
    fixedBase F.toAlgHom (fun k _ hk => hFoff k hk) (a i)
  have hFL : F L = L + (H - X x) := by
    calc
      F L = ∑ j ∈ J, (c j * X j + (c j * d j) * (H - X x)) := by
        dsimp only [L]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [map_mul, hFc, hF]
        simp only [v, if_pos hj, mul_add, mul_assoc]
      _ = L + (H - X x) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcd, one_mul]
  have hEx : E (X x) = X x + L := by
    simpa only [u, if_pos rfl] using hE x
  have he : (E.trans F) (X x) = e Polynomial.X := by
    change F (E (X x)) = e Polynomial.X
    rw [hEx, map_add, hFoff x hx, hFL, hs]
    abel
  let g := e.trans (E.trans F).symm
  have hs' : g Polynomial.X = X x := by
    change (E.trans F).symm (e Polynomial.X) = X x
    rw [← he, AlgEquiv.symm_apply_apply]
  apply cancellation_of_quadratic_slice n A g
  simp [hs']
```

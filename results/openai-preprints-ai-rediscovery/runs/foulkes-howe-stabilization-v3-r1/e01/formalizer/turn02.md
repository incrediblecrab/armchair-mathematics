```lean
open scoped BigOperators

namespace Decode
noncomputable section

private abbrev R (a d : ℕ) := MvPolynomial (Fin a × Fin d) ℂ
private abbrev Ex (a d : ℕ) := (Fin a × Fin d) →₀ ℕ

private def atom {a d : ℕ} (i : Fin a) : Option (Fin d) → R a d
  | none => 1
  | some l => MvPolynomial.X (i, l)

private def tick {a d : ℕ} (i : Fin a) : Option (Fin d) → Ex a d
  | none => 0
  | some l => Finsupp.single (i,l) 1

private theorem atom_eq {a d : ℕ} (i : Fin a) (l : Option (Fin d)) :
    atom i l = MvPolynomial.monomial (tick i l) 1 := by
  cases l <;> rfl

private theorem mono_prod {a d : ℕ} {I : Type*} (s : Finset I) (f : I → Ex a d) :
    (∏ i ∈ s, (MvPolynomial.monomial (f i) 1 : R a d)) =
      MvPolynomial.monomial (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, MvPolynomial.monomial_mul]

private def exponent {a b d : ℕ} (K : Finset (Fin b))
    (c : Fin a → Fin b → Option (Fin d)) : Ex a d :=
  ∑ i, ∑ h ∈ K, tick i (c i h)

private def word {a b d : ℕ} (K : Finset (Fin b))
    (c : Fin a → Fin b → Option (Fin d)) : R a d :=
  ∏ i, ∏ h ∈ K, atom i (c i h)

private theorem word_eq {a b d : ℕ} (K : Finset (Fin b))
    (c : Fin a → Fin b → Option (Fin d)) :
    word K c = MvPolynomial.monomial (exponent K c) 1 := by
  simp only [word, atom_eq, mono_prod, exponent]

private theorem tick_apply {a d : ℕ} (i k : Fin a) (l : Option (Fin d)) (j : Fin d) :
    tick i l (k,j) = if i = k then (if l = some j then 1 else 0) else 0 := by
  classical
  cases l with
  | none => simp [tick]
  | some t =>
    by_cases h : i = k <;> by_cases ht : t = j <;> simp [tick, h, ht]

private theorem exponent_apply {a b d : ℕ} (K : Finset (Fin b))
    (c : Fin a → Fin b → Option (Fin d)) (i : Fin a) (j : Fin d) :
    exponent K c (i,j) = (K.filter (fun h => c i h = some j)).card := by
  classical
  simp only [exponent, Finsupp.finsetSum_apply, tick_apply]
  calc
    _ = ∑ k : Fin a, if k = i then
          (K.filter (fun h => c k h = some j)).card else 0 := by
            apply Finset.sum_congr rfl
            intro k _
            by_cases h : k = i <;> simp [h, Finset.sum_boole]
    _ = _ := by simp

private theorem row_decode {a b d : ℕ} {A : Type*} [CommMonoid A]
    (K : Finset (Fin b)) (c : Fin a → Fin b → Option (Fin d))
    (v : Fin d → A) (w : A) (i : Fin a) :
    w ^ (K.card - ∑ j, exponent K c (i,j)) * ∏ j, v j ^ exponent K c (i,j) =
      ∏ h ∈ K, (c i h).elim w v := by
  classical
  let N (o : Option (Fin d)) := (K.filter (fun h => c i h = o)).card
  have hn : N none + ∑ j, N (some j) = K.card := by
    simpa [N, Fintype.sum_option] using
      Finset.sum_fiberwise K (c i) (fun _ => (1 : ℕ))
  have hs : K.card - ∑ j, N (some j) = N none := by omega
  simp_rw [exponent_apply]
  change w ^ (K.card - ∑ j, N (some j)) * ∏ j, v j ^ N (some j) = _
  rw [hs]
  calc
    _ = ∏ o : Option (Fin d), (o.elim w v) ^ N o := by
      rw [Fintype.prod_option]; rfl
    _ = ∏ o : Option (Fin d), ∏ h ∈ K.filter (fun h => c i h = o), (c i h).elim w v := by
      apply Finset.prod_congr rfl
      intro o _
      change _ ^ (K.filter _).card = _
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro h hh
      rw [(Finset.mem_filter.mp hh).2]
    _ = _ := Finset.prod_fiberwise K (c i) _

variable {a b d : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]

private def fill (K : Finset (Fin b)) (v : Fin d → V) (w : V) (t : Fin b → V)
    (c : Fin a → Fin b → Option (Fin d)) (i : Fin a) (h : Fin b) : V :=
  if h ∈ K then (c i h).elim w v else t h

private def rawRow (K : Finset (Fin b)) (v : Fin d → V) (w : V) (t : Fin b → V)
    (n : Ex a d) (i : Fin a) : SymmetricAlgebra ℂ V :=
  (SymmetricAlgebra.ι ℂ V w) ^ (K.card - ∑ j, n (i,j)) *
    (∏ j, (SymmetricAlgebra.ι ℂ V (v j)) ^ n (i,j)) *
    ∏ h ∈ Kᶜ, SymmetricAlgebra.ι ℂ V (t h)

private theorem rawRow_exp (K : Finset (Fin b)) (v : Fin d → V) (w : V) (t : Fin b → V)
    (c : Fin a → Fin b → Option (Fin d)) (i : Fin a) :
    rawRow K v w t (exponent K c) i = symMonomialRaw b V (fill K v w t c i) := by
  classical
  unfold rawRow symMonomialRaw
  rw [row_decode K c (fun j => SymmetricAlgebra.ι ℂ V (v j)) (SymmetricAlgebra.ι ℂ V w) i,
    ← Finset.prod_mul_prod_compl K (fun h => SymmetricAlgebra.ι ℂ V (fill K v w t c i h))]
  congr 1
  · apply Finset.prod_congr rfl
    intro h hh
    cases he : c i h <;> simp [fill, hh, he]
  · apply Finset.prod_congr rfl
    intro h hh
    simp [fill, Finset.mem_compl.mp hh]

private def pack (b : ℕ) (z : SymmetricAlgebra ℂ V) : SymPow b V := by
  classical
  exact if h : z ∈ symPowSubmodule b V then ⟨z,h⟩ else 0

private theorem pack_mono (y : Fin b → V) :
    pack b (symMonomialRaw b V y) = symMonomial b V y := by
  classical
  simp only [pack, dif_pos (symMonomial b V y).property]
  rfl

private def polyLin {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (f : Ex a d → Z) :
    R a d →ₗ[ℂ] Z :=
  Finsupp.lsum ℂ (fun n => (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (f n))

private theorem polyLin_mono {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (f : Ex a d → Z) (n : Ex a d) :
    polyLin f (MvPolynomial.monomial n 1) = f n := by
  change Finsupp.lsum ℂ _ (Finsupp.single n (1 : ℂ)) = _
  rw [Finsupp.lsum_single]
  simp

private def decode (K : Finset (Fin b)) (v : Fin d → V) (w : V) (t : Fin b → V) :
    R a d →ₗ[ℂ] SymPow a (SymPow b V) :=
  polyLin (fun n => symMonomial a (SymPow b V) (fun i => pack b (rawRow K v w t n i)))

private theorem decode_word (K : Finset (Fin b)) (v : Fin d → V) (w : V) (t : Fin b → V)
    (c : Fin a → Fin b → Option (Fin d)) :
    decode K v w t (word K c) =
      symMonomial a (SymPow b V) (fun i => symMonomial b V (fill K v w t c i)) := by
  rw [word_eq, decode, polyLin_mono]
  simp only [rawRow_exp, pack_mono]

private def col (g : Fin a → Option (Fin d)) : R a d :=
  ∑ σ : Equiv.Perm (Fin a), ∏ i, atom (σ i) (g i)

private def flipPerm (a : ℕ) : Equiv.Perm (Equiv.Perm (Fin a)) where
  toFun σ := σ.symm
  invFun σ := σ.symm
  left_inv _ := rfl
  right_inv _ := rfl

private theorem col_alt (g : Fin a → Option (Fin d)) :
    col g = ∑ σ : Equiv.Perm (Fin a), ∏ i, atom i (g (σ i)) := by
  apply Fintype.sum_equiv (flipPerm a)
  intro σ
  change (∏ i, atom (σ i) (g i)) = ∏ i, atom i (g (σ.symm i))
  simpa using σ.prod_comp (fun i => atom i (g (σ.symm i)))

private theorem prod_col (K : Finset (Fin b)) (g : Fin b → Fin a → Option (Fin d))
    (hg : ∀ h, h ∉ K → ∀ i, g h i = none) :
    (∏ h, col (g h)) = ∑ σ : Fin b → Equiv.Perm (Fin a),
      word K (fun i h => g h (σ h i)) := by
  classical
  simp_rw [col_alt]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  symm
  apply Finset.prod_subset (Finset.subset_univ K)
  intro h _ hnot
  simp [hg h hnot, atom]

private theorem full_range (K : Finset (Fin b)) (v : Fin d → V) (w : V) (t : Fin b → V)
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)) (hμ : IsCanonicalMap a b V μ)
    (g : Fin b → Fin a → Option (Fin d)) (hg : ∀ h, h ∉ K → ∀ i, g h i = none) :
    decode K v w t (∏ h, col (g h)) ∈ LinearMap.range μ := by
  classical
  let y (h : Fin b) (i : Fin a) := if h ∈ K then (g h i).elim w v else t h
  have hn : ((a.factorial : ℂ) ^ b) ≠ 0 := by positivity
  refine ⟨((a.factorial : ℂ) ^ b) •
    symMonomial b (SymPow a V) (fun h => symMonomial a V (y h)), ?_⟩
  rw [map_smul, hμ y, prod_col K g hg, map_sum]
  simp only [canonicalFormula, smul_smul, mul_inv_cancel₀ hn, one_smul, decode_word] <;> rfl

private theorem active_range (K : Finset (Fin b)) (e : Fin d ≃ ↥K)
    (v : Fin d → V) (w : V) (t : Fin b → V)
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)) (hμ : IsCanonicalMap a b V μ)
    (C : Fin d → Fin a → Option (Fin d)) :
    decode K v w t (∏ j, col (C j)) ∈ LinearMap.range μ := by
  classical
  let g (h : Fin b) : Fin a → Option (Fin d) :=
    if hh : h ∈ K then C (e.symm ⟨h,hh⟩) else fun _ => none
  have hg (h : Fin b) (hh : h ∉ K) (i : Fin a) : g h i = none := by simp [g, hh]
  have hK : (∏ h ∈ K, col (g h)) = ∏ j, col (C j) := calc
    _ = ∏ h : ↥K, col (g h.val) := Finset.prod_subtype K (fun _ => Iff.rfl) _
    _ = _ := by
      rw [← Equiv.prod_comp e (fun h : ↥K => col (g h.val))]
      simp [g]
  let q : ℂ := (a.factorial : ℂ) ^ Kᶜ.card
  have hq : q ≠ 0 := by dsimp [q]; positivity
  have hrest : (∏ h ∈ Kᶜ, col (g h)) = algebraMap ℂ (R a d) q := by
    calc
      _ = ∏ _h ∈ Kᶜ, (a.factorial : R a d) := by
        apply Finset.prod_congr rfl
        intro h hh
        simp [col, hg h (Finset.mem_compl.mp hh), atom, Fintype.card_perm]
      _ = _ := by simp [q]
  have hprod : (∏ h, col (g h)) = q • (∏ j, col (C j)) := by
    rw [← Finset.prod_mul_prod_compl K, hK, hrest, Algebra.smul_def, mul_comm]
  have H := full_range K v w t μ hμ g hg
  rw [hprod, map_smul] at H
  exact ((LinearMap.range μ).smul_mem_iff hq).mp H

end
end Decode
```

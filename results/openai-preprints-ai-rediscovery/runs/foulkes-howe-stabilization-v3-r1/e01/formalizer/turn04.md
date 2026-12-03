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
  unfold pack
  split
  · rfl
  · rename_i h
    exact (h (symMonomial b V y).property).elim

private def polyLin {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (f : Ex a d → Z) :
    R a d →ₗ[ℂ] Z :=
  (MvPolynomial.basisMonomials (Fin a × Fin d) ℂ).constr ℂ f

private theorem polyLin_mono {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (f : Ex a d → Z) (n : Ex a d) :
    polyLin f (MvPolynomial.monomial n 1) = f n := by
  let B := MvPolynomial.basisMonomials (Fin a × Fin d) ℂ
  have h : B n = MvPolynomial.monomial n 1 := rfl
  rw [← h]
  change B.constr ℂ f (B n) = f n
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
  simpa using Equiv.prod_comp σ (fun i => atom i (g (σ.symm i)))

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
  have hn : ((a.factorial : ℂ) ^ b) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero a)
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
  have hq : q ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero a)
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

private def orbitCode (J : Finset (Fin b)) (e : Fin d ≃ Fin a × ↥J)
    (σ : Equiv.Perm (Fin a)) (i : Fin a) (h : Fin b) : Option (Fin d) :=
  if hh : h ∈ J then some (e.symm (σ.symm i, ⟨h,hh⟩)) else none

private theorem orbit_word (J K : Finset (Fin b)) (hJK : J ⊆ K)
    (e : Fin d ≃ Fin a × ↥J) (σ : Equiv.Perm (Fin a)) :
    (∏ l : Fin d, (MvPolynomial.X (σ (e l).1,l) : R a d)) =
      word K (orbitCode J e σ) := by
  classical
  calc
    _ = ∏ p : Fin a × ↥J, (MvPolynomial.X (σ p.1, e.symm p) : R a d) := by
      simpa only [Equiv.symm_apply_apply] using
        Equiv.prod_comp e (fun p => (MvPolynomial.X (σ p.1,e.symm p) : R a d))
    _ = ∏ k : Fin a, ∏ h : ↥J, (MvPolynomial.X (σ k,e.symm (k,h)) : R a d) :=
      Fintype.prod_prod_type _
    _ = ∏ i : Fin a, ∏ h : ↥J, (MvPolynomial.X (i,e.symm (σ.symm i,h)) : R a d) := by
      simpa only [Equiv.symm_apply_apply] using Equiv.prod_comp σ
        (fun i => ∏ h : ↥J, (MvPolynomial.X (i,e.symm (σ.symm i,h)) : R a d))
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      calc
        _ = ∏ h : ↥J, atom i (orbitCode J e σ i h.val) := by simp [orbitCode, atom]
        _ = ∏ h ∈ J, atom i (orbitCode J e σ i h) := by
          symm
          exact Finset.prod_subtype J (fun _ => Iff.rfl)
            (fun h : Fin b => atom i (orbitCode J e σ i h))
        _ = _ := by
          apply Finset.prod_subset hJK
          intro h _ hnot
          simp [orbitCode, hnot, atom]

private theorem orbit_target (x : Fin a → Fin b → V) (J K : Finset (Fin b))
    (hJK : J ⊆ K) (e : Fin d ≃ Fin a × ↥J) (w : V) (t : Fin b → V)
    (hw : ∀ i h, h ∈ K → h ∉ J → x i h = w)
    (ht : ∀ i h, h ∉ K → x i h = t h) (σ : Equiv.Perm (Fin a)) :
    decode K (fun l => x (e l).1 (e l).2.val) w t
        (∏ l : Fin d, (MvPolynomial.X (σ (e l).1,l) : R a d)) =
      symMonomial a (SymPow b V) (fun i => symMonomial b V (x i)) := by
  classical
  rw [orbit_word J K hJK e σ, decode_word]
  have hf (i : Fin a) : fill K (fun l => x (e l).1 (e l).2.val) w t (orbitCode J e σ) i =
      x (σ.symm i) := by
    funext h
    by_cases hj : h ∈ J
    · simp [fill, hJK hj, orbitCode, hj]
    · by_cases hk : h ∈ K
      · simp [fill, hk, orbitCode, hj, hw _ _ hk hj]
      · simp [fill, hk, ht _ _ hk]
  simp_rw [hf]
  apply Subtype.ext
  exact Equiv.prod_comp σ.symm
    (fun i => SymmetricAlgebra.ι ℂ (SymPow b V) (symMonomial b V (x i)))

theorem padded_mem_range (ha : 2 ≤ a)
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)) (hμ : IsCanonicalMap a b V μ)
    (x : Fin a → Fin b → V) (J S : Finset (Fin b)) (w : V)
    (hJS : Disjoint J S) (hcard : (a - 1) * J.card ≤ S.card)
    (hc : ∀ j : Fin b, j ∉ J → ∀ i i' : Fin a, x i j = x i' j)
    (hw : ∀ j ∈ S, ∀ i : Fin a, x i j = w) :
    symMonomial a (SymPow b V) (fun i => symMonomial b V (x i)) ∈ LinearMap.range μ := by
  classical
  obtain ⟨S', hs'S, hs'⟩ := Finset.exists_subset_card_eq hcard
  have hdis : Disjoint J S' := hJS.mono_right hs'S
  let K := J ∪ S'
  let d := a * J.card
  have hK : K.card = d := by
    change (J ∪ S').card = a * J.card
    rw [Finset.card_union_of_disjoint hdis, hs']
    calc
      _ = ((a-1)+1)*J.card := by ring
      _ = _ := by rw [show (a-1)+1 = a by omega]
  let eK : Fin d ≃ ↥K := Fintype.equivOfCardEq (by simp [hK])
  let e : Fin d ≃ Fin a × ↥J := Fintype.equivOfCardEq (by simp [d])
  let t (j : Fin b) := x (⟨0, by omega⟩ : Fin a) j
  let v (l : Fin d) := x (e l).1 (e l).2.val
  let L : R a d →ₗ[ℂ] SymPow a (SymPow b V) := decode K v w t
  have hJK : J ⊆ K := Finset.subset_union_left
  have hp : Submodule.span ℂ (Set.range (fun C : Fin d → Fin a → Option (Fin d) =>
      ∏ j, col (C j))) ≤ (LinearMap.range μ).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨C, rfl⟩
    exact active_range K eK v w t μ hμ C
  have hm := hp (orbit_sum_mem_column_span a d (fun l => (e l).1))
  change L (∑ σ : Equiv.Perm (Fin a), ∏ l : Fin d, (MvPolynomial.X (σ (e l).1,l) : R a d)) ∈
    LinearMap.range μ at hm
  have hterm (σ : Equiv.Perm (Fin a)) :
      L (∏ l : Fin d, (MvPolynomial.X (σ (e l).1,l) : R a d)) =
        symMonomial a (SymPow b V) (fun i => symMonomial b V (x i)) := by
    apply orbit_target x J K hJK e w t
    · intro i h hk hj
      exact hw h (hs'S ((Finset.mem_union.mp hk).resolve_left hj)) i
    · intro i h hk
      exact hc h (fun hj => hk (hJK hj)) i _
  simp only [map_sum, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin] at hm
  have hn : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  apply ((LinearMap.range μ).smul_mem_iff hn).mp
  simpa only [Nat.cast_smul_eq_nsmul] using hm

end
end Decode

theorem answer_P : P.{u} := by
  refine ⟨6, ?_⟩
  intro V _ _ _ a b ha hb
  obtain ⟨μ₀, h₀, _⟩ := canonical_existsUnique a b (Fin a → ℂ)
  obtain ⟨μ, hμ, uniq⟩ := canonical_existsUnique a b V
  refine ⟨μ, hμ, surjective_of_surjective_on_fin a b μ₀ h₀ ?_ V μ hμ, uniq⟩
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← padded_monomials_span a b ha hb]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, J, S, w, hJS, hcard, hc, hw, rfl⟩
  exact Decode.padded_mem_range ha μ₀ h₀ x J S w hJS hcard hc hw
```

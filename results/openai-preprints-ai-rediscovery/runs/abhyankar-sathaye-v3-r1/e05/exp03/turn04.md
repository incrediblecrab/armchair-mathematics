```lean
open MvPolynomial

theorem pencil_hopfian {R : Type*} [CommRing R] [IsNoetherianRing R]
    (f : R →+* R) (hf : Function.Surjective f) : Function.Injective f := by
  classical
  let j : ℕ → R →+* R := Nat.rec (RingHom.id R) (fun _ g => f.comp g)
  let I (k : ℕ) := RingHom.ker (j k)
  have hs (k : ℕ) : Function.Surjective (j k) := by
    induction k with
    | zero => exact Function.surjective_id
    | succ k ih => exact hf.comp ih
  obtain ⟨J, ⟨k, rfl⟩, hmax⟩ :=
    (wellFounded_gt : WellFounded ((· > ·) : Ideal R → Ideal R → Prop)).has_min
      (Set.range I) ⟨I 0, 0, rfl⟩
  have hle : I k ≤ I (k + 1) := by
    intro x hx
    change f (j k x) = 0
    change j k x = 0 at hx
    rw [hx, map_zero]
  have hback : I (k + 1) ≤ I k := by
    by_contra hn
    exact hmax (I (k + 1)) ⟨k + 1, rfl⟩ (lt_of_le_not_ge hle hn)
  intro a b hab
  obtain ⟨x, hx⟩ := hs k (a - b)
  have hm : x ∈ I (k + 1) := by
    change f (j k x) = 0
    rw [hx, map_sub, hab, sub_self]
  exact sub_eq_zero.mp (hx.symm.trans (show j k x = 0 from hback hm))

theorem pencil_generic_aut {n k : ℕ}
    (b : Fin k → MvPolynomial (Fin n) ℂ)
    (hb : Algebra.adjoin ℂ (Set.range b) = ⊤)
    (f : ℂ → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (M : Matrix (Fin k) (Fin k) (Polynomial ℂ))
    (h0 : (Polynomial.evalRingHom (0 : ℂ)).mapMatrix M = 1)
    (hM : ∀ c i, f c (b i) = ∑ j, ((M i j).eval c) • b j) :
    M.det ≠ 0 ∧ ∀ c : ℂ, M.det.eval c ≠ 0 →
      ∃ e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ,
        e.toAlgHom = f c := by
  classical
  constructor
  · intro h
    have hh := (Polynomial.evalRingHom (0 : ℂ)).map_det M
    rw [h, map_zero, h0, Matrix.det_one] at hh
    exact zero_ne_one hh
  intro c hc
  let A := (Polynomial.evalRingHom c).mapMatrix M
  have ha : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    change ((Polynomial.evalRingHom c).mapMatrix M).det ≠ 0
    rwa [← RingHom.map_det]
  have hinv := Matrix.nonsing_inv_mul A ha
  have hlin (i : Fin k) : ∑ j, A⁻¹ i j • f c (b j) = b i := by
    simp_rw [hM, Finset.smul_sum, smul_smul]
    change (∑ j, ∑ l, (A⁻¹ i j * A j l) • b l) = b i
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, hinv]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      simp [Matrix.one_apply, Ne.symm hl]
    · simp
  have hs : Function.Surjective (f c) := by
    apply (AlgHom.range_eq_top _).mp
    apply top_unique
    rw [← hb]
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    refine ⟨∑ j, A⁻¹ i j • b j, ?_⟩
    change (f c).toLinearMap (∑ j, A⁻¹ i j • b j) = b i
    simpa only [map_sum, map_smul] using hlin i
  exact ⟨AlgEquiv.ofBijective (f c) ⟨pencil_hopfian (f c).toRingHom hs, hs⟩, rfl⟩

theorem pencil_scalar_cofactor {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin n) ℂ} (hF : QuotientIsPolynomialRing n F)
    (G : MvPolynomial (Fin n) (Polynomial ℂ)) (δ : Polynomial ℂ) (hδ : δ ≠ 0)
    (hgen : ∀ c : ℂ, δ.eval c ≠ 0 →
      ∃ e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ,
        e F = (F - C c) * MvPolynomial.map (Polynomial.evalRingHom c) G) :
    ∃ g : Polynomial ℂ, G = C g := by
  classical
  have hI : Irreducible F := by
    simpa using Problem.allFibers_irreducible hn hF 0
  have hs (c : ℂ) (hc : δ.eval c ≠ 0) :
      ∃ a : ℂ, MvPolynomial.map (Polynomial.evalRingHom c) G = C a := by
    obtain ⟨e, he⟩ := hgen c hc
    have hu := (((MulEquiv.irreducible_iff e).2 hI).isUnit_or_isUnit he).resolve_left
      (Problem.allFibers_irreducible hn hF c).not_isUnit
    exact ⟨_, totalDegree_eq_zero_iff_eq_C.mp (isUnit_iff_totalDegree_of_isReduced.mp hu).2⟩
  refine ⟨G.coeff 0, ?_⟩
  apply MvPolynomial.ext
  intro m
  by_cases hm : 0 = m
  · subst m
    simp
  rw [MvPolynomial.coeff_C, if_neg hm]
  have hz : G.coeff m * δ = 0 := by
    apply Polynomial.funext
    intro c
    by_cases hc : δ.eval c = 0
    · simp [hc]
    obtain ⟨a, ha⟩ := hs c hc
    have h := congrArg (fun p : MvPolynomial (Fin n) ℂ => p.coeff m) ha
    change (MvPolynomial.map (Polynomial.evalRingHom c) G).coeff m = (C a).coeff m at h
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C, if_neg hm] at h
    have hc' : (G.coeff m).eval c = 0 := h
    simp [hc']
  exact (mul_eq_zero.mp hz).resolve_right hδ
```

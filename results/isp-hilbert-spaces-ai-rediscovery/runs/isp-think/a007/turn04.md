```lean
open Polynomial in
/-- For a dense-range operator with a free dense polynomial orbit, no finite
moment horizon suffices for prescribed packet detection. One fixed polynomial
tail realizes every primal observation. Every finite-dimensional subspace of
that same tail can be annihilated while realizing any dual observation. -/
theorem finite_horizons_miss_a_fixed_polynomial_tail
    {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) (hT : DenseRange T)
    (J : Polynomial ℂ →ₗ[ℂ] H) (hinj : Function.Injective J) (hJ : DenseRange J)
    (hshift : ∀ p : Polynomial ℂ, T (J p) = J (X * p))
    (Q : H →L[ℂ] E) (hQ : Function.Surjective Q) :
    ∃ d : ℕ, DenseRange (fun p : Polynomial ℂ => J (X ^ d * p)) ∧
      (∀ a : E, ∃ p : Polynomial ℂ, Q (J (X ^ d * p)) = a) ∧
      ∀ (F : Submodule ℂ H) [FiniteDimensional ℂ F],
        (∀ x ∈ F, ∃ p : Polynomial ℂ, J (X ^ d * p) = x) →
        ∀ b : E, ∃ y ∈ Fᗮ, Q y = b := by
  classical
  let A (n : ℕ) : Polynomial ℂ →ₗ[ℂ] H :=
    { toFun := fun p => J (X ^ n * p)
      map_add' := fun p q => by simp only [mul_add, map_add]
      map_smul' := fun c p => by
        change J (X ^ n * (c • p)) = c • J (X ^ n * p)
        rw [mul_smul_comm, map_smul] }
  have step (n : ℕ) (p : Polynomial ℂ) : T (A n p) = A (n + 1) p := by
    change T (J (X ^ n * p)) = J (X ^ (n + 1) * p)
    rw [hshift, pow_succ', mul_assoc]
  have dense (n : ℕ) : DenseRange (A n) := by
    induction n with
    | zero =>
      have he : A 0 = J := by
        apply LinearMap.ext
        intro p
        change J (X ^ 0 * p) = J p
        simp
      simpa only [he] using hJ
    | succ n ih =>
      have hs : Set.range (A n) ⊆ T ⁻¹' closure (Set.range (A (n + 1))) := by
        rintro _ ⟨p, rfl⟩
        exact subset_closure ⟨p, (step n p).symm⟩
      have ht : Set.range T ⊆ closure (Set.range (A (n + 1))) := by
        rintro _ ⟨x, rfl⟩
        exact closure_minimal hs (isClosed_closure.preimage T.continuous) (ih x)
      exact fun x => closure_minimal ht isClosed_closure (hT x)
  have anti : Antitone (fun n : ℕ => (A n).range) := by
    intro i j hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    rintro _ ⟨p, rfl⟩
    refine ⟨X ^ k * p, ?_⟩
    change J (X ^ i * (X ^ k * p)) = J (X ^ (i + k) * p)
    simp only [pow_add, mul_assoc]
  have vanish (x : H) (hx : ∀ n, x ∈ (A n).range) : x = 0 := by
    obtain ⟨p, hp⟩ := hx 0
    change J (X ^ 0 * p) = x at hp
    simp only [pow_zero, one_mul] at hp
    by_contra hn
    have hp0 : p ≠ 0 := fun hz => hn (by rw [← hp, hz, map_zero])
    obtain ⟨q, hq⟩ := hx (p.natDegree + 1)
    change J (X ^ (p.natDegree + 1) * q) = x at hq
    have he := hinj (hq.trans hp.symm)
    have hq0 : q ≠ 0 := fun hz => hp0 (by rw [← he, hz, mul_zero])
    have hd := congrArg (fun r : Polynomial ℂ => r.natDegree) he
    change (X ^ (p.natDegree + 1) * q).natDegree = p.natDegree at hd
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hq0, natDegree_X_pow] at hd
    omega
  let S (n : ℕ) := (A n).range.comap Q.adjoint.toLinearMap
  let r (n : ℕ) := Module.finrank ℂ (S n)
  have hex : ∃ k : ℕ, ∃ n, r n = k := ⟨r 0, 0, rfl⟩
  obtain ⟨d, hd⟩ := Nat.find_spec hex
  have hmin (n : ℕ) : r d ≤ r n := by
    rw [hd]
    exact Nat.find_min' hex ⟨n, rfl⟩
  have hrow (z : E) (hz : Q.adjoint z ∈ (A d).range) : Q.adjoint z = 0 := by
    apply vanish
    intro n
    by_cases hn : n ≤ d
    · exact anti hn hz
    · have hle : S n ≤ S d := fun y hy => anti (show d ≤ n by omega) hy
      have he : S n = S d := Submodule.eq_of_le_of_finrank_le hle (hmin n)
      change z ∈ S n
      rw [he]
      exact hz
  have reprF {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
      (f : G →L[ℂ] ℂ) (z : G) :
      inner ℂ ((InnerProductSpace.toDual ℂ G).symm f) z = f z := by
    change ((InnerProductSpace.toDual ℂ G) ((InnerProductSpace.toDual ℂ G).symm f)) z = f z
    rw [(InnerProductSpace.toDual ℂ G).apply_symm_apply]
  refine ⟨d, dense d, ?_, ?_⟩
  · intro a
    obtain ⟨x, rfl⟩ := hQ a
    let R := (A d).range.map Q.toLinearMap
    have hs : Set.range (A d) ⊆ Q ⁻¹' (R : Set E) := by
      rintro _ ⟨p, rfl⟩
      exact ⟨A d p, ⟨p, rfl⟩, rfl⟩
    have hm : Q x ∈ R :=
      closure_minimal hs (R.isClosed_of_finiteDimensional.preimage Q.continuous) (dense d x)
    obtain ⟨v, ⟨p, rfl⟩, hv⟩ := hm
    exact ⟨p, hv⟩
  · intro F _ hF b
    let V := Fᗮ.map Q.toLinearMap
    change b ∈ V
    by_contra hb
    obtain ⟨g, hgb, hgV⟩ :=
      normalized_annihilator_of_notMem V V.isClosed_of_finiteDimensional b hb
    let k := (InnerProductSpace.toDual ℂ E).symm g
    have hkill (y : H) (hy : y ∈ Fᗮ) : inner ℂ (Q.adjoint k) y = 0 := by
      rw [Q.adjoint_inner_left, show inner ℂ k (Q y) = g (Q y) from reprF g _]
      exact hgV (show Q y ∈ V from ⟨y, hy, rfl⟩)
    have hm : Q.adjoint k ∈ F := by
      by_contra hn
      obtain ⟨f, hf, hfF⟩ :=
        normalized_annihilator_of_notMem F F.isClosed_of_finiteDimensional (Q.adjoint k) hn
      let v := (InnerProductSpace.toDual ℂ H).symm f
      have hv : v ∈ Fᗮ := (F.mem_orthogonal _).mpr
        (fun x hx => inner_eq_zero_symm.mp ((reprF f x).trans (hfF hx)))
      have hz : inner ℂ v (Q.adjoint k) = 0 := inner_eq_zero_symm.mp (hkill v hv)
      exact one_ne_zero (hf.symm.trans ((reprF f _).symm.trans hz))
    have hz := hrow k (hF _ hm)
    obtain ⟨x, hx⟩ := hQ b
    have hh : inner ℂ (Q.adjoint k) x = 1 := by
      rw [Q.adjoint_inner_left, hx, show inner ℂ k b = g b from reprF g b, hgb]
    exact zero_ne_one (by simpa only [hz, inner_zero_left] using hh)
```

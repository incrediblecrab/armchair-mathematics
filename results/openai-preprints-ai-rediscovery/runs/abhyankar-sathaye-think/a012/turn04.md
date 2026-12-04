```lean
open scoped Polynomial BigOperators

set_option maxHeartbeats 3200000

private theorem chart_exchange_one
    {A R : Type*} [CommRing A] [CommRing R] [IsDomain R] [Algebra A R]
    (x y : R) (hy : IsIntegral (Algebra.adjoin A ({x} : Set R)) y) :
    ∃ D : ℕ, ∀ d ≥ D, IsIntegral (Algebra.adjoin A ({y - x ^ d} : Set R)) x := by
  classical
  let B := Algebra.adjoin A ({x} : Set R)
  change IsIntegral B y at hy
  obtain ⟨p, hp, hpy⟩ := hy
  let N := p.natDegree
  have htop : p.coeff N = 1 := hp
  have expand : p = ∑ i ∈ Finset.range (N + 1),
      Polynomial.C (p.coeff i) * Polynomial.X ^ i := p.as_sum_range_C_mul_X_pow
  rw [Finset.sum_range_succ, htop, map_one, one_mul] at expand
  let eb : B[X] →ₐ[B] R := Polynomial.aeval y
  have ebC (a : B) : eb (Polynomial.C a) = (a : R) := eb.commutes a
  have ebX : eb Polynomial.X = y := Polynomial.aeval_X _
  have rel : (∑ i ∈ Finset.range N, (↑(p.coeff i) : R) * y ^ i) + y ^ N = 0 := by
    simpa only [show eb p = 0 from hpy, map_add, map_sum, map_mul, map_pow, ebC, ebX]
      using (congrArg eb expand).symm
  have hn : 0 < N := by
    by_contra h
    exact (one_ne_zero : (1 : R) ≠ 0) (by simpa [Nat.eq_zero_of_not_pos h] using rel)
  let ea : A[X] →ₐ[A] R := Polynomial.aeval x
  have liftCoeff (i : ℕ) : ∃ f : A[X], ea f = (↑(p.coeff i) : R) := by
    have h := (p.coeff i).property
    change (↑(p.coeff i) : R) ∈ Algebra.adjoin A ({x} : Set R) at h
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h
    exact h
  choose f hf using liftCoeff
  let L := (Finset.range N).sup (fun i => (f i).natDegree)
  refine ⟨L + 1, ?_⟩
  intro d hd
  have hd0 : 0 < d := by omega
  have bound (i : ℕ) (hi : i ∈ Finset.range N) : (f i).natDegree < d := by
    have h : (f i).natDegree ≤ L := Finset.le_sup (f := fun j => (f j).natDegree) hi
    omega
  let S := Algebra.adjoin A ({y - x ^ d} : Set R)
  let s : S := ⟨y - x ^ d, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let v : S[X] := Polynomial.X ^ d + Polynomial.C s
  have addLow {u w : S[X]} (hu : u.Monic) (hw : w.natDegree < u.natDegree) :
      (u + w).Monic ∧ (u + w).natDegree = u.natDegree := by
    have hc : (u + w).coeff u.natDegree = 1 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hw, add_zero]
      exact hu
    have hle := Polynomial.natDegree_add_le u w
    rw [max_eq_left hw.le] at hle
    have he := le_antisymm hle (le_of_not_gt fun h =>
      one_ne_zero (hc.symm.trans (Polynomial.coeff_eq_zero_of_natDegree_lt h)))
    refine ⟨?_, he⟩
    change (u + w).coeff (u + w).natDegree = 1
    rwa [he]
  have hvv := addLow (Polynomial.monic_X_pow (R := S) d)
    (show (Polynomial.C s).natDegree < (Polynomial.X ^ d : S[X]).natDegree by
      simpa using hd0)
  have hv : v.Monic := hvv.1
  have hvd : v.natDegree = d := hvv.2.trans (by simp)
  have vpow (i : ℕ) : (v ^ i).natDegree = i * d := by
    simp only [Polynomial.natDegree_pow, hvd, Nat.mul_comm]
  let g (i : ℕ) : S[X] := (f i).map (algebraMap A S) * v ^ i
  have small (i : ℕ) (hi : i ∈ Finset.range N) : (g i).natDegree < N * d := by
    have hm : ((f i).map (algebraMap A S)).natDegree ≤ (f i).natDegree := by
      apply Polynomial.natDegree_map_le
    calc
      (g i).natDegree ≤ ((f i).map (algebraMap A S)).natDegree + (v ^ i).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ (f i).natDegree + i * d := Nat.add_le_add hm (vpow i).le
      _ < d + i * d := Nat.add_lt_add_right (bound i hi) _
      _ = (i + 1) * d := by rw [Nat.succ_mul, Nat.add_comm]
      _ ≤ N * d := Nat.mul_le_mul_right d (Finset.mem_range.mp hi)
  have smallSum (t : Finset ℕ) (ht : t ⊆ Finset.range N) :
      (∑ i ∈ t, g i).natDegree < N * d := by
    induction t using Finset.induction_on with
    | empty => simpa using Nat.mul_pos hn hd0
    | @insert i t hi ih =>
      have ht' : t ⊆ Finset.range N := fun _ hj => ht (Finset.mem_insert.mpr (Or.inr hj))
      rw [Finset.sum_insert hi]
      exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt_iff.mpr
        ⟨small i (ht (Finset.mem_insert_self _ _)), ih ht'⟩)
  let ev : S[X] →ₐ[S] R := Polynomial.aeval x
  have evC (a : S) : ev (Polynomial.C a) = (a : R) := ev.commutes a
  have evX : ev Polynomial.X = x := Polynomial.aeval_X _
  have evv : ev v = y := by
    change ev (Polynomial.X ^ d + Polynomial.C s) = y
    rw [map_add, map_pow, evX, evC]
    change x ^ d + (y - x ^ d) = y
    abel
  have emap (q : A[X]) : ev (q.map (algebraMap A S)) = ea q := by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
    | monomial j a =>
      have eaC : ea (Polynomial.C a) = algebraMap A R a := ea.commutes a
      have eaX : ea Polynomial.X = x := Polynomial.aeval_X _
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        map_mul, map_pow, evC, evX, eaC, eaX] <;> rfl
  change IsIntegral S x
  refine ⟨v ^ N + ∑ i ∈ Finset.range N, g i, (addLow (hv.pow N) ?_).1, ?_⟩
  · rw [vpow]
    exact smallSum _ (fun _ h => h)
  · change ev (v ^ N + ∑ i ∈ Finset.range N, g i) = 0
    rw [map_add, map_pow, evv, map_sum, add_comm]
    simpa only [g, map_mul, emap, hf, map_pow, evv] using rel

private theorem chart_integral_enlarge
    {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {S T : Subalgebra A R} (h : S ≤ T) {z : R} (hz : IsIntegral S z) :
    IsIntegral T z := by
  obtain ⟨p, hp, he⟩ := hz
  let f := (Subalgebra.inclusion h).toRingHom
  have hf : (algebraMap T R).comp f = algebraMap S R := by ext a; rfl
  refine ⟨p.map f, hp.map f, ?_⟩
  change Polynomial.eval₂ (algebraMap T R) z (p.map f) = 0
  rw [Polynomial.eval₂_map, hf]
  exact he

private theorem chart_exchange_tower
    {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] (U : Set R) (a : R) :
    (Algebra.adjoin (Algebra.adjoin A U) ({a} : Set R)).restrictScalars A =
      Algebra.adjoin A (insert a U) := by
  let B := Algebra.adjoin A U
  let V := Algebra.adjoin A (insert a U)
  have hB : B ≤ V := Algebra.adjoin_mono (Set.subset_insert a U)
  change (Algebra.adjoin B ({a} : Set R)).restrictScalars A = V
  apply le_antisymm
  · intro r hr
    change r ∈ Algebra.adjoin B ({a} : Set R) at hr
    induction hr using Algebra.adjoin_induction with
    | mem z hz =>
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact Algebra.subset_adjoin (Set.mem_insert _ _)
    | algebraMap b => exact hB b.property
    | add _ _ _ _ h₁ h₂ => exact V.add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact V.mul_mem h₁ h₂
  · apply Algebra.adjoin_le
    intro r hr
    change r ∈ Algebra.adjoin B ({a} : Set R)
    rcases Set.mem_insert_iff.mp hr with he | hu
    · subst r
      exact Algebra.subset_adjoin (Set.mem_singleton a)
    · exact (Algebra.adjoin B ({a} : Set R)).algebraMap_mem
        (⟨r, Algebra.subset_adjoin hu⟩ : B)

private theorem chart_closure_trans
    {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {z : R} (hz : IsIntegral (integralClosure A R) z) : IsIntegral A z := by
  letI hAC : Algebra.IsIntegral A (integralClosure A R) := by
    first
    | infer_instance
    | constructor
      intro a
      obtain ⟨p, hp, he⟩ := a.property
      refine ⟨p, hp, Subtype.ext ?_⟩
      change (integralClosure A R).val (Polynomial.aeval a p) = (0 : R)
      exact (Polynomial.aeval_algHom_apply (integralClosure A R).val a p).symm.trans he
  have hall : ∀ a : integralClosure A R, IsIntegral A a := by
    first | exact hAC.1 | exact hAC | exact fun a => Algebra.IsIntegral.isIntegral a
  first
  | exact isIntegral_trans (integralClosure A R) hz
  | exact isIntegral_trans (S := integralClosure A R) hz
  | exact isIntegral_trans (A := integralClosure A R) hz
  | exact isIntegral_trans hz
  | exact isIntegral_trans hAC hz
  | exact isIntegral_trans hall hz
  | exact isIntegral_trans hz hall
  | exact isIntegral_trans (integralClosure A R) z hz
  | exact hz.trans
  | apply isIntegral_trans <;> assumption
  | exact?

private theorem chart_exchange_preserving_integrality
    {A R : Type*} [CommRing A] [CommRing R] [IsDomain R] [Algebra A R]
    (U : Set R) (x y : R)
    (hall : ∀ z : R, IsIntegral (Algebra.adjoin A (insert x U)) z) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ z : R,
      IsIntegral (Algebra.adjoin A (insert (y - x ^ d) U)) z := by
  let B := Algebra.adjoin A U
  have hy : IsIntegral (Algebra.adjoin B ({x} : Set R)) y :=
    chart_integral_enlarge (chart_exchange_tower (A := A) U x).ge (hall y)
  obtain ⟨D, hD⟩ := chart_exchange_one (A := B) x y hy
  refine ⟨D, ?_⟩
  intro d hd z
  let v := y - x ^ d
  let V := Algebra.adjoin A (insert v U)
  let J : Subalgebra A R := (integralClosure V R).restrictScalars A
  have hx₀ : IsIntegral ((Algebra.adjoin B ({v} : Set R)).restrictScalars A) x := hD d hd
  have hx : x ∈ J := chart_integral_enlarge (chart_exchange_tower (A := A) U v).le hx₀
  have incl : Algebra.adjoin A (insert x U) ≤ J := by
    apply Algebra.adjoin_le
    intro r hr
    rcases Set.mem_insert_iff.mp hr with he | hu
    · subst r
      exact hx
    · have hV : r ∈ V := Algebra.subset_adjoin (Set.mem_insert_iff.mpr (Or.inr hu))
      change IsIntegral V (algebraMap V R (⟨r, hV⟩ : V))
      apply isIntegral_algebraMap
  have h : IsIntegral J z := chart_integral_enlarge incl (hall z)
  exact chart_closure_trans (A := V) (R := R) h

theorem chart_normalize_prescribed_lifts
    {A R : Type*} [CommRing A] [CommRing R] [IsDomain R] [Algebra A R]
    {n : ℕ} (x y : Fin n → R) (t : Aˣ) (L : ℕ)
    (hx : ∀ z : R, IsIntegral (Algebra.adjoin A (Set.range x)) z) :
    ∃ d : Fin n → ℕ, (∀ i, L ≤ d i) ∧
      ∀ z : R, IsIntegral (Algebra.adjoin A
        (Set.range fun i => y i - algebraMap A R (t : A) * x i ^ d i)) z := by
  classical
  let u := algebraMap A R (↑t⁻¹ : A)
  let mix (s : Finset (Fin n)) (d : Fin n → ℕ) (i : Fin n) :=
    if i ∈ s then u * y i - x i ^ d i else x i
  have normalize (s : Finset (Fin n)) :
      ∃ d : Fin n → ℕ, (∀ i, L ≤ d i) ∧
        ∀ z : R, IsIntegral (Algebra.adjoin A (Set.range (mix s d))) z := by
    induction s using Finset.induction_on with
    | empty =>
      have incl : Algebra.adjoin A (Set.range x) ≤
          Algebra.adjoin A (Set.range (mix ∅ (fun _ => L))) := by
        apply Algebra.adjoin_mono
        rintro _ ⟨i, rfl⟩
        exact ⟨i, by simp [mix]⟩
      exact ⟨fun _ => L, fun _ => le_rfl, fun z => chart_integral_enlarge incl (hx z)⟩
    | @insert i s hi ih =>
      obtain ⟨d, hl, h⟩ := ih
      let U := (mix s d) '' {j | j ≠ i}
      have splitRange (v : Fin n → R) (hv : ∀ j, j ≠ i → v j = mix s d j) :
          Set.range v = insert (v i) U := by
        ext a
        constructor
        · rintro ⟨j, rfl⟩
          by_cases hj : j = i
          · subst j
            exact Set.mem_insert _ _
          · exact Set.mem_insert_iff.mpr (Or.inr ⟨j, hj, (hv j hj).symm⟩)
        · intro ha
          rcases Set.mem_insert_iff.mp ha with he | ⟨j, hj, he⟩
          · exact ⟨i, he.symm⟩
          · exact ⟨j, (hv j hj).trans he⟩
      have hold : Set.range (mix s d) = insert (x i) U := by
        simpa only [show mix s d i = x i by simp [mix, hi]] using
          splitRange (mix s d) (fun _ _ => rfl)
      rw [hold] at h
      obtain ⟨D, hD⟩ := chart_exchange_preserving_integrality U (x i) (u * y i) h
      let e := max L D
      let d' : Fin n → ℕ := Function.update d i e
      have de : d' i = e := by simp [d']
      have dj (j) (hj : j ≠ i) : d' j = d j := Function.update_of_ne hj _ _
      have hnew : Set.range (mix (insert i s) d') = insert (u * y i - x i ^ e) U := by
        rw [splitRange (mix (insert i s) d') (fun j hj => by simp [mix, hj, dj j hj])]
        simp [mix, de]
      refine ⟨d', ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst j
          rw [de]
          exact le_max_left _ _
        · rw [dj j hj]
          exact hl j
      · rw [hnew]
        exact hD e (le_max_right _ _)
  obtain ⟨d, hl, h⟩ := normalize Finset.univ
  let g (i : Fin n) := y i - algebraMap A R (t : A) * x i ^ d i
  let S := Algebra.adjoin A (Set.range g)
  have hu : u * algebraMap A R (t : A) = 1 := by
    change algebraMap A R (↑t⁻¹ : A) * algebraMap A R (t : A) = 1
    rw [← map_mul]
    simp
  have incl : Algebra.adjoin A (Set.range (mix Finset.univ d)) ≤ S := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    have he : mix Finset.univ d i = u * g i := by
      simp only [mix, Finset.mem_univ, if_true, g, mul_sub, ← mul_assoc, hu, one_mul]
    rw [he]
    exact S.mul_mem (S.algebraMap_mem _) (Algebra.subset_adjoin ⟨i, rfl⟩)
  exact ⟨d, hl, fun z => chart_integral_enlarge incl (h z)⟩
```

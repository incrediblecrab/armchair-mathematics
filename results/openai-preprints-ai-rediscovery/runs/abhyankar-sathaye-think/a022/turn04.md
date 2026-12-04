```lean
open scoped Polynomial in
theorem modification_integral_fiber_descent
    {A : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    (a b : A) (ha : a ≠ 0) (I : Ideal A[X])
    (hI : I = Ideal.span {Polynomial.C a * Polynomial.X + Polynomial.C b})
    [I.IsPrime] (w : A[X] ⧸ I) (hw : IsIntegral A w) :
    ∃ d : A, algebraMap A (A[X] ⧸ I) d = w ∧
      ∀ c : A, IsUnit (Ideal.Quotient.mk (Ideal.span {d - c}) a) →
        Nonempty ((A ⧸ Ideal.span {d - c}) ≃ₐ[A]
          ((A[X] ⧸ I) ⧸ Ideal.span {w - algebraMap A (A[X] ⧸ I) c})) := by
  classical
  let B := A[X] ⧸ I
  let K := FractionRing A
  let u : A →+* B := algebraMap A B
  let j : A →+* K := algebraMap A K
  let q := Ideal.Quotient.mkₐ A I
  let x : B := q Polynomial.X
  have qC (r : A) : q (Polynomial.C r) = u r := q.commutes r
  have rel : u a * x = -u b := by
    have hm : Polynomial.C a * Polynomial.X + Polynomial.C b ∈ I := by
      rw [hI]
      exact Ideal.subset_span (Set.mem_singleton _)
    have h : q (Polynomial.C a * Polynomial.X + Polynomial.C b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hm
    simp only [map_add, map_mul, qC] at h
    change u a * x + u b = 0 at h
    linear_combination h
  have hj : Function.Injective j := IsFractionRing.injective A K
  have hja : j a ≠ 0 := fun h => ha (hj (h.trans (map_zero j).symm))
  let v : K := -(j b) / j a
  have hval : j a * v + j b = 0 := by
    dsimp only [v]
    field_simp [hja] <;> ring
  let E : A[X] →ₐ[A] K := Polynomial.aeval v
  have eC (r : A) : E (Polynomial.C r) = j r := E.commutes r
  have eX : E Polynomial.X = v := Polynomial.aeval_X _
  have kills (p : A[X]) (hp : p ∈ I) : E p = 0 := by
    rw [hI] at hp
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hp
    simp only [ht, map_mul, map_add, eC, eX, hval, zero_mul]
  let l : B →ₐ[A] K := Ideal.Quotient.liftₐ I E kills
  have lu (r : A) : l (u r) = j r := l.commutes r
  have iu : Function.Injective u := by
    intro r s h
    exact hj (by simpa only [lu] using congrArg l h)
  have hua : u a ≠ 0 := fun h => ha (iu (h.trans (map_zero u).symm))
  have clearDen (s : B) : ∃ m : ℕ, ∃ t : A, u a ^ m * s = u t := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective A I s
    refine Polynomial.recOnHorner
      (M := fun p => ∃ m : ℕ, ∃ t : A, u a ^ m * q p = u t) p ?_ ?_ ?_
    · exact ⟨0, 0, by simp⟩
    · intro p r _ _ ih
      obtain ⟨m, t, ht⟩ := ih
      exact ⟨m, t + a ^ m * r, by
        rw [map_add q, qC, mul_add, ht, map_add u, map_mul u, map_pow u]⟩
    · intro p _ ih
      obtain ⟨m, t, ht⟩ := ih
      refine ⟨m + 1, (-b) * t, ?_⟩
      calc
        _ = (u a * x) * (u a ^ m * q p) := by
          dsimp only [x]
          rw [map_mul, pow_succ]
          ring
        _ = _ := by rw [rel, ht, map_mul, map_neg]
  have il : Function.Injective l := by
    apply (injective_iff_map_eq_zero l).2
    intro s hs
    obtain ⟨m, t, ht⟩ := clearDen s
    have h := congrArg l ht
    rw [map_mul, hs, mul_zero, lu] at h
    have ht0 : t = 0 := hj (h.symm.trans (map_zero j).symm)
    rw [ht0, map_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ hua)
  have hwK : IsIntegral A (l w) := by
    first | exact hw.map l | exact IsIntegral.map l hw | exact?
  obtain ⟨d, hd⟩ : ∃ d : A, j d = l w := by
    first | exact IsIntegrallyClosed.isIntegral_iff.mp hwK | exact?
  have hdw : u d = w := il ((lu d).trans hd)
  refine ⟨d, hdw, ?_⟩
  intro c hc
  let J : Ideal A := Ideal.span {d - c}
  let L : Ideal B := Ideal.span {w - u c}
  let p := Ideal.Quotient.mkₐ A J
  let π := Ideal.Quotient.mkₐ A L
  let g : A →ₐ[A] B ⧸ L := π.comp (Algebra.ofId A B)
  have hdc : w - u c = u (d - c) := by rw [← hdw, map_sub]
  have hg (t : A) (ht : t ∈ J) : g t = 0 := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ht
    change Ideal.Quotient.mk L (u t) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr ⟨u r, by rw [hr, map_mul, hdc]⟩)
  let f := Ideal.Quotient.liftₐ J g hg
  have hf (t : A) : f (p t) = π (u t) :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp J g hg) t
  have hpdc : p (d - c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨U, hU⟩ : IsUnit (p a) := hc
  let ai : A ⧸ J := ↑(U⁻¹)
  have hinv (m : ℕ) : ai ^ m * (p a) ^ m = 1 := by
    rw [← mul_pow, ← hU]
    simp [ai]
  refine ⟨AlgEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · apply (injective_iff_map_eq_zero f).2
    intro y hy
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mkₐ_surjective A J y
    have hz : π (u t) = 0 := (hf t).symm.trans hy
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    obtain ⟨m, r, hr⟩ := clearDen s
    have he : a ^ m * t = (d - c) * r := by
      apply iu
      simp only [map_mul, map_pow]
      rw [hs, hdc, ← hr]
      ring
    have h := congrArg p he
    simp only [map_mul, map_pow, hpdc, zero_mul] at h
    calc
      p t = (ai ^ m * (p a) ^ m) * p t := by rw [hinv, one_mul]
      _ = 0 := by rw [mul_assoc, h, mul_zero]
  · intro y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mkₐ_surjective A L y
    obtain ⟨m, t, ht⟩ := clearDen s
    refine ⟨ai ^ m * p t, ?_⟩
    change f (ai ^ m * p t) = π s
    have hπ : π (u a) ^ m * π s = π (u t) := by
      simpa only [map_mul, map_pow] using congrArg π ht
    have hpow : f ((p a) ^ m) = π (u a) ^ m :=
      (map_pow f (p a) m).trans (congrArg (fun z : B ⧸ L => z ^ m) (hf a))
    have hcancel : f (ai ^ m) * π (u a) ^ m = (1 : B ⧸ L) := calc
      _ = f (ai ^ m) * f ((p a) ^ m) :=
        congrArg (fun z : B ⧸ L => f (ai ^ m) * z) hpow.symm
      _ = f (ai ^ m * (p a) ^ m) := (map_mul f _ _).symm
      _ = 1 := by rw [hinv, map_one]
    calc
      f (ai ^ m * p t) = f (ai ^ m) * π (u t) := by rw [map_mul, hf]
      _ = f (ai ^ m) * (π (u a) ^ m * π s) :=
        congrArg (fun z : B ⧸ L => f (ai ^ m) * z) hπ.symm
      _ = (f (ai ^ m) * π (u a) ^ m) * π s := by
        first
        | exact (mul_assoc (f (ai ^ m)) (π (u a) ^ m) (π s)).symm
        | obtain ⟨r, hr⟩ := Ideal.Quotient.mkₐ_surjective A L (f (ai ^ m))
          obtain ⟨v', hv'⟩ := Ideal.Quotient.mkₐ_surjective A L (π (u a) ^ m)
          change π r = f (ai ^ m) at hr
          change π v' = π (u a) ^ m at hv'
          rw [← hr, ← hv']
          simpa only [map_mul] using congrArg π (mul_assoc r v' s).symm
        | ring
      _ = (1 : B ⧸ L) * π s := congrArg (fun z : B ⧸ L => z * π s) hcancel
      _ = π s := by
        first
        | exact one_mul (π s)
        | simpa only [map_mul, map_one] using congrArg π (one_mul s)
        | change π ((1 : B) * s) = π s
          exact congrArg π (one_mul s)
```

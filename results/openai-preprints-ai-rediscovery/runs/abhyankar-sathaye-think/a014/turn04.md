```lean
open MvPolynomial
open scoped Polynomial

noncomputable def axisSlice {m : ℕ} (c : ℂ) :
    MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  aeval (Fin.cases (C c) X)

theorem axisSlice_X {m : ℕ} (c : ℂ) (i : Fin (m + 1)) :
    axisSlice c (X i) = (Fin.cases (C c) X : Fin (m + 1) → MvPolynomial (Fin m) ℂ) i :=
  MvPolynomial.aeval_X _ _

theorem axisSlice_quotient_equiv {m : ℕ} (F : MvPolynomial (Fin (m + 1)) ℂ)
    (e : (MvPolynomial (Fin (m + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (c : ℂ) :
    Nonempty ((MvPolynomial (Fin m) ℂ ⧸ Ideal.span {axisSlice c F}) ≃ₐ[ℂ]
      (MvPolynomial (Fin m) ℂ ⧸ Ideal.span {e (Ideal.Quotient.mk _ (X 0)) - C c})) := by
  let R := MvPolynomial (Fin (m + 1)) ℂ
  let B := MvPolynomial (Fin m) ℂ
  let r : R →ₐ[ℂ] B := axisSlice c
  let b : B →ₐ[ℂ] R := rename Fin.succ
  let q := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have h0 : r (X 0) = C c := by simpa using axisSlice_X (m := m) c 0
  have hs (j : Fin m) : r (X j.succ) = X j := by simpa using axisSlice_X c j.succ
  have hbX (j : Fin m) : b (X j) = X j.succ := by
    change (rename (R := ℂ) (Fin.succ : Fin m → Fin (m + 1))) (X j) = X j.succ
    apply MvPolynomial.rename_X
  have hb : ∀ f, r (b f) = f := by
    have h : r.comp b = AlgHom.id ℂ B := by
      apply MvPolynomial.algHom_ext
      intro j
      change r (b (X j)) = X j
      rw [hbX, hs]
    exact fun f => DFunLike.congr_fun h f
  let I : Ideal R := Ideal.span {X 0 - C c}
  let π := Ideal.Quotient.mkₐ ℂ I
  have hπ : (π.comp b).comp r = π := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change π (b (r (X 0))) = π (X 0)
      rw [h0, show b (C c) = C c from b.commutes c]
      exact (Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))).symm
    · change π (b (r (X j.succ))) = π (X j.succ)
      rw [hs, hbX]
  have hr : RingHom.ker r = I := by
    apply le_antisymm
    · intro f hf
      change r f = 0 at hf
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change π f = 0
      have hh : π (b (r f)) = π f := DFunLike.congr_fun hπ f
      rw [← hh, hf, map_zero, map_zero]
    · apply Ideal.span_le.mpr
      intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      change r (X 0 - C c) = 0
      rw [map_sub, h0, show r (C c) = C c from r.commutes c, sub_self]
  let K : Ideal B := Ideal.span {q (X 0) - C c}
  let t := Ideal.Quotient.mkₐ ℂ K
  have ht : RingHom.ker t = K := by
    ext z
    exact Ideal.Quotient.eq_zero_iff_mem
  have hmap : Ideal.map q (RingHom.ker r) = RingHom.ker t := by
    rw [hr, ht]
    change Ideal.map q (Ideal.span {X 0 - C c}) = Ideal.span {q (X 0) - C c}
    rw [Ideal.map_span, Set.image_singleton, map_sub, show q (C c) = C c from q.commutes c]
  have hk : RingHom.ker q = Ideal.span {F} := by
    ext z
    change e (Ideal.Quotient.mk _ z) = 0 ↔ _
    rw [← map_zero e, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  exact Problem.fixedSquare_quotient F q r b t
    (e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ _))
    (Ideal.Quotient.mkₐ_surjective ℂ _) hb hk hmap

theorem irreducible_axisSlices_of_polynomial_slice {m : ℕ} (hm : 1 ≤ m)
    {F : MvPolynomial (Fin (m + 1)) ℂ} (hF : QuotientIsPolynomialRing (m + 1) F)
    {a : ℂ} (ha : QuotientIsPolynomialRing m (axisSlice a F)) (c : ℂ) :
    Irreducible (axisSlice c F) := by
  obtain ⟨e⟩ := hF
  let B := MvPolynomial (Fin m) ℂ
  let u : B := e (Ideal.Quotient.mk _ (X 0))
  obtain ⟨ea⟩ := axisSlice_quotient_equiv F e a
  obtain ⟨η⟩ := ha
  have hu : QuotientIsPolynomialRing m (u - C a) := ⟨ea.symm.trans η⟩
  have hi : Irreducible (u - C c) := by
    have h := Problem.allFibers_irreducible hm hu (c - a)
    have he : u - C a - C (c - a) = u - C c := by rw [map_sub]; abel
    rwa [he] at h
  let J : Ideal B := Ideal.span {u - C c}
  letI : J.IsPrime := (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime
  let L : Ideal B := Ideal.span {axisSlice c F}
  obtain ⟨ec⟩ : Nonempty ((B ⧸ L) ≃ₐ[ℂ] (B ⧸ J)) := axisSlice_quotient_equiv F e c
  have hp : L.IsPrime := (Ideal.Quotient.isDomain_iff_prime L).mp
    (Function.Injective.isDomain ec ec.injective)
  have hn : axisSlice c F ≠ 0 := by
    intro hz
    let s := Ideal.Quotient.mkₐ ℂ L
    have hinj : Function.Injective s := by
      intro x y h
      have hxy : x - y ∈ Ideal.span {axisSlice c F} := Ideal.Quotient.eq.mp h
      rw [hz, Ideal.span_singleton_zero, Ideal.mem_bot] at hxy
      exact sub_eq_zero.mp hxy
    let d := ec.symm.trans (AlgEquiv.ofBijective s
      ⟨hinj, Ideal.Quotient.mkₐ_surjective ℂ L⟩).symm
    let π := Ideal.Quotient.mkₐ ℂ J
    let v := d.toAlgHom.comp π
    have hv : Function.Surjective v := d.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ J)
    apply hi.ne_zero
    apply Problem.pencil_hopfian v.toRingHom hv
    have hk : π (u - C c) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    exact congrArg d (hk.trans (map_zero π).symm)
  exact ((Ideal.span_singleton_prime hn).mp hp).irreducible

private theorem axis_aeval_natural {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (s : A →ₐ[ℂ] B) (x : A) (p : ℂ[X]) :
    s (Polynomial.aeval x p) = Polynomial.aeval (s x) p := by
  have h : s.comp (Polynomial.aeval x) = Polynomial.aeval (s x) := by
    apply Polynomial.algHom_ext
    change s (Polynomial.aeval x Polynomial.X) = Polynomial.aeval (s x) Polynomial.X
    rw [Polynomial.aeval_X, Polynomial.aeval_X]
  exact DFunLike.congr_fun h p

private theorem axis_unscale {T : Type*} [CommRing T] (f : ℂ →+* T)
    {b : ℂ} (hb : b ≠ 0) (w : T) :
    -(f (b⁻¹) * -(f b * w)) = w := by
  have h : f (b⁻¹) * f b = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hb, map_one]
  calc
    _ = (f (b⁻¹) * f b) * w := by ring
    _ = w := by rw [h, one_mul]

private theorem axis_linear_plane {b : ℂ} (hb : b ≠ 0) (p : ℂ[X]) :
    QuotientIsPolynomialRing 2 (C b * X 1 + Polynomial.aeval (X 0) p) := by
  let S := MvPolynomial (Fin 2) ℂ
  let B := MvPolynomial (Fin 1) ℂ
  let x : S := X 0
  let y : S := X 1
  let t : B := X 0
  let F := C b * y + Polynomial.aeval x p
  let J : Ideal S := Ideal.span {F}
  let q := Ideal.Quotient.mkₐ ℂ J
  let v : B := -(C b⁻¹ * Polynomial.aeval t p)
  let s : S →ₐ[ℂ] B := aeval ![t, v]
  have sx : s x = t := MvPolynomial.aeval_X _ _
  have sy : s y = v := MvPolynomial.aeval_X _ _
  have H : s F = 0 := by
    change s (C b * y + Polynomial.aeval x p) = 0
    rw [map_add, map_mul, sy, show s (C b) = C b from s.commutes b, axis_aeval_natural, sx]
    change C b * -(C b⁻¹ * Polynomial.aeval t p) + Polynomial.aeval t p = 0
    rw [mul_neg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul, neg_add_cancel]
  have kills (w : S) (hw : w ∈ J) : s w = 0 := by
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hw
    rw [hd, map_mul, H, zero_mul]
  let ss := Ideal.Quotient.liftₐ J s kills
  have hss (w : S) : ss (q w) = s w :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp J s kills) w
  let l : B →ₐ[ℂ] S ⧸ J := aeval (fun _ => q x)
  have lt : l t = q x := MvPolynomial.aeval_X _ _
  have sl : ss.comp l = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    change ss (l t) = t
    rw [lt, hss, sx]
  have lv : l v = q y := by
    have hF : q F = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F))
    have he : algebraMap ℂ (S ⧸ J) b * q y + Polynomial.aeval (q x) p = 0 := by
      simpa only [F, map_add, map_mul, axis_aeval_natural,
        show q (C b) = algebraMap ℂ (S ⧸ J) b from q.commutes b] using hF
    have hp : Polynomial.aeval (q x) p = -(algebraMap ℂ (S ⧸ J) b * q y) := by
      linear_combination he
    change l (-(C b⁻¹ * Polynomial.aeval t p)) = q y
    rw [map_neg, map_mul, show l (C b⁻¹) = algebraMap ℂ (S ⧸ J) b⁻¹ from l.commutes _,
      axis_aeval_natural, lt, hp]
    exact axis_unscale (algebraMap ℂ (S ⧸ J)) hb (q y)
  have hls : l.comp s = q := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact (congrArg l sx).trans lt
    · exact (congrArg l sy).trans lv
  refine ⟨AlgEquiv.ofAlgHom ss l sl ?_⟩
  apply AlgHom.ext
  intro z
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ J z
  change l (ss (q w)) = q w
  rw [hss]
  exact DFunLike.congr_fun hls w

private theorem axis_linear_of_irreducible (v : ℂ[X])
    (hi : Irreducible (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) v)) :
    ∃ b d : ℂ, b ≠ 0 ∧ v = Polynomial.C b * Polynomial.X + Polynomial.C d := by
  let S := MvPolynomial (Fin 2) ℂ
  let A : ℂ[X] →ₐ[ℂ] S := Polynomial.aeval (X 0)
  let r : S →ₐ[ℂ] ℂ[X] := aeval (fun _ => Polynomial.X)
  have hr : r.comp A = AlgHom.id ℂ _ := by
    apply Polynomial.algHom_ext
    change r (Polynomial.aeval (X 0 : S) Polynomial.X) = Polynomial.X
    rw [Polynomial.aeval_X]
    exact MvPolynomial.aeval_X _ _
  have ret (p : ℂ[X]) : r (A p) = p := DFunLike.congr_fun hr p
  change Irreducible (A v) at hi
  have hv : Irreducible v := by
    refine irreducible_iff.mpr ⟨fun hu => hi.not_isUnit (hu.map A), ?_⟩
    intro g h hgh
    have H : A v = A g * A h := by rw [hgh, map_mul]
    rcases hi.isUnit_or_isUnit H with hu | hu
    · exact Or.inl (by simpa only [ret] using hu.map r)
    · exact Or.inr (by simpa only [ret] using hu.map r)
  have rootCase (s : Multiset ℂ) : s = 0 ∨ ∃ a, a ∈ s := by
    induction s using Multiset.induction_on with
    | empty => exact Or.inl rfl
    | cons a s _ => exact Or.inr ⟨a, by simp⟩
  rcases rootCase v.roots with hn | ⟨a, ha⟩
  · have h : v = Polynomial.C v.leadingCoeff := by
      simpa [hn] using (IsAlgClosed.splits v).eq_prod_roots
    have hu : IsUnit (Polynomial.C v.leadingCoeff) :=
      (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hv.ne_zero)).map Polynomial.C
    exact (hv.not_isUnit (h.symm ▸ hu)).elim
  · obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hv.ne_zero).mp ha)
    have hu := (hv.isUnit_or_isUnit hq).resolve_left (Polynomial.not_isUnit_X_sub_C a)
    obtain ⟨b, hb, he⟩ := Polynomial.isUnit_iff.mp hu
    refine ⟨b, -(a * b), isUnit_iff_ne_zero.mp hb, ?_⟩
    rw [hq, ← he, map_neg, map_mul]
    ring

theorem coordinate_of_univariate_linear_coefficient
    (k : ℂ[X]) (hk : k ≠ 0) (p : (ℂ[X])[X])
    (hF : QuotientIsPolynomialRing 3
      (Problem.planeCoeffHom k * X 2 + p.eval₂ Problem.planeCoeffHom (X 1))) :
    IsCoordinate 3 (Problem.planeCoeffHom k * X 2 + p.eval₂ Problem.planeCoeffHom (X 1)) := by
  let F := Problem.planeCoeffHom k * X 2 + p.eval₂ Problem.planeCoeffHom (X 1)
  have slice (c : ℂ) : axisSlice (m := 2) c F =
      C (k.eval c) * X 1 + Polynomial.aeval (X 0) (p.map (Polynomial.evalRingHom c)) := by
    let s := axisSlice (m := 2) c
    have h0 : s (X 0) = C c := by simpa using axisSlice_X (m := 2) c 0
    have hs (j : Fin 2) : s (X j.succ) = X j := by simpa using axisSlice_X c j.succ
    have h1 : s (X 1) = X 0 := hs 0
    have h2 : s (X 2) = X 1 := hs 1
    have scalar (v : ℂ[X]) : s (Problem.planeCoeffHom v) = C (v.eval c) := by
      induction v using Polynomial.induction_on' with
      | add f g hf hg => simp only [map_add, Polynomial.eval_add, hf, hg]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        have hC : Problem.planeCoeffHom (Polynomial.C a) = C a :=
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 3) ℂ)).commutes a
        have hX : Problem.planeCoeffHom Polynomial.X = X 0 := Polynomial.aeval_X _
        simp only [map_mul, map_pow, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, hC, hX, h0, show s (C a) = C a from s.commutes a]
    have tail (v : (ℂ[X])[X]) : s (v.eval₂ Problem.planeCoeffHom (X 1)) =
        Polynomial.aeval (X (0 : Fin 2)) (v.map (Polynomial.evalRingHom c)) := by
      induction v using Polynomial.induction_on' with
      | add f g hf hg =>
        simp only [Polynomial.eval₂_add, Polynomial.map_add, map_add, hf, hg]
      | monomial n f =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        have hC (a : ℂ) :
            Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) (Polynomial.C a) = C a :=
          (Polynomial.aeval _).commutes a
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C,
          Polynomial.eval₂_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
          Polynomial.map_X, map_mul, map_pow, h1, scalar, hC, Polynomial.aeval_X] <;> rfl
    change s (Problem.planeCoeffHom k * X 2 + p.eval₂ Problem.planeCoeffHom (X 1)) = _
    rw [map_add, map_mul, scalar, h2, tail]
  obtain ⟨a, ha⟩ : ∃ a : ℂ, k.eval a ≠ 0 := by
    by_contra! h
    exact hk (Polynomial.funext fun z => by simpa using h z)
  have good : QuotientIsPolynomialRing 2 (axisSlice a F) := by
    rw [slice]
    exact axis_linear_plane ha _
  have fibers (c : ℂ) (hc : k.IsRoot c) :
      ∃ b d : ℂ, b ≠ 0 ∧ p.map (Polynomial.evalRingHom c) =
        Polynomial.C b * Polynomial.X + Polynomial.C d := by
    have hi := irreducible_axisSlices_of_polynomial_slice (m := 2) (by decide)
      (F := F) hF good c
    rw [slice, show k.eval c = 0 from hc, map_zero, zero_mul, zero_add] at hi
    exact axis_linear_of_irreducible _ hi
  obtain ⟨d, hl, hr⟩ := Problem.inverse_mod_of_linear_fibers k hk p fibers
  exact Problem.coordinate_of_inverse_mod k hk p d hl hr
```

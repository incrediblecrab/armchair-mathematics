```lean
namespace IrreducibleConeBlocks

noncomputable def line {ι : Type} (e : ι → ℝ) :
    MvPolynomial ι ℝ →+* Polynomial (MvPolynomial ι ℝ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.C (e i)) * Polynomial.X -
      Polynomial.C (MvPolynomial.X i))

set_option maxHeartbeats 800000 in
private theorem specialize {ι : Type} (e x : ι → ℝ) (p : MvPolynomial ι ℝ) :
    (line e p).map (MvPolynomial.eval x) = linePolynomial p e x := by
  let G := MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))
  have hX (i : ι) :
      (line e (MvPolynomial.X i)).map (MvPolynomial.eval x) = G (MvPolynomial.X i) := by
    simp [line, G]
  change (line e p).map (MvPolynomial.eval x) = G p
  induction p using MvPolynomial.induction_on with
  | C a => simp [line, G]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, Polynomial.map_mul, hp, map_mul, hX]

private theorem shift {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (s : ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial p e (x + s • e)) =
      Polynomial.aeval (t - (s : ℂ)) (linePolynomial p e x) := by
  let F (z : ℂ) (y : ι → ℝ) : MvPolynomial ι ℝ →+* ℂ :=
    (Polynomial.aeval z).toRingHom.comp (MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (y i)))
  change F t (x + s • e) p = F (t - (s : ℂ)) x p
  have hX (i : ι) :
      F t (x + s • e) (MvPolynomial.X i) = F (t - (s : ℂ)) x (MvPolynomial.X i) := by
    simp [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  induction p using MvPolynomial.induction_on with
  | C a => simp [F]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, hX]

private theorem cut {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (s : ℝ) :
    x + s • e ∈ hyperbolicityCone p e ↔
      ∀ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0 →
        t.im = 0 ∧ 0 ≤ t.re + s := by
  constructor
  · intro h t ht
    have h' := h (t + (s : ℂ)) (by rw [shift, add_sub_cancel_right]; exact ht)
    simpa [Complex.add_im, Complex.add_re] using h'
  · intro h t ht
    rw [shift] at ht
    simpa [Complex.sub_im, Complex.sub_re] using h (t - (s : ℂ)) ht

private theorem minCut {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ)
    (hr : ∀ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0 → t.im = 0)
    (hex : ∃ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0) :
    ∃ u : ℂ, Polynomial.aeval u (linePolynomial p e x) = 0 ∧
      ∀ s : ℝ, x + s • e ∈ hyperbolicityCone p e ↔ 0 ≤ u.re + s := by
  classical
  let f := (linePolynomial p e x).map (algebraMap ℝ ℂ)
  have heval (t : ℂ) : f.eval t = Polynomial.aeval t (linePolynomial p e x) := by
    simp only [f, Polynomial.eval_map, Polynomial.aeval_def]
  have hf : f ≠ 0 := by
    intro hz
    have hi := hr Complex.I (by rw [← heval, hz]; simp)
    simp at hi
  let S := f.roots.toFinset
  have hS (t : ℂ) : t ∈ S ↔ Polynomial.aeval t (linePolynomial p e x) = 0 := by
    simp only [S, Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot, heval]
  obtain ⟨t, ht⟩ := hex
  obtain ⟨u, hu, hmin⟩ := S.exists_min_image Complex.re ⟨t, (hS t).2 ht⟩
  refine ⟨u, (hS u).1 hu, fun s => ?_⟩
  rw [cut]
  exact ⟨fun h => (h u ((hS u).1 hu)).2, fun h v hv =>
    ⟨hr v hv, h.trans (add_le_add (hmin v ((hS v).2 hv)) le_rfl)⟩⟩

private theorem commonRoot {ι : Type} (p q : MvPolynomial ι ℝ) (e x : ι → ℝ)
    (hp : IsHyperbolic p e) (hK : hyperbolicityCone p e = hyperbolicityCone q e)
    (hex : ∃ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0) :
    ∃ u : ℂ, Polynomial.aeval u (linePolynomial p e x) = 0 ∧
      Polynomial.aeval u (linePolynomial q e x) = 0 := by
  obtain ⟨u, hu, hcut⟩ := minCut p e x (hp.2.2 x) hex
  have hqcut (s : ℝ) : x + s • e ∈ hyperbolicityCone q e ↔ 0 ≤ u.re + s := by
    rw [← hK]
    exact hcut s
  have hqr (t : ℂ) (ht : Polynomial.aeval t (linePolynomial q e x) = 0) : t.im = 0 :=
    (((cut q e x (-u.re)).1 ((hqcut _).2 (by linarith))) t ht).1
  have hqe : ∃ t : ℂ, Polynomial.aeval t (linePolynomial q e x) = 0 := by
    by_contra hn
    have hh := (hqcut (-u.re - 1)).1 ((cut q e x _).2
      (fun t ht => False.elim (hn ⟨t, ht⟩)))
    linarith
  obtain ⟨v, hv, hvcut⟩ := minCut q e x hqr hqe
  have h₁ := (hvcut (-u.re)).1 ((hqcut _).2 (by linarith))
  have h₂ := (hqcut (-v.re)).1 ((hvcut _).2 (by linarith))
  have huv : u = v := Complex.ext (by linarith) ((hp.2.2 x u hu).trans (hqr v hv).symm)
  exact ⟨u, hu, huv.symm ▸ hv⟩

private theorem clearDen {R : Type} [CommRing R] [IsDomain R]
    (U : Polynomial (FractionRing R)) :
    ∃ c : R, c ≠ 0 ∧ ∃ A : Polynomial R,
      A.map (algebraMap R (FractionRing R)) =
        Polynomial.C (algebraMap R (FractionRing R) c) * U := by
  induction U using Polynomial.induction_on' with
  | add U V hU hV =>
    obtain ⟨c, hc, A, hA⟩ := hU
    obtain ⟨d, hd, B, hB⟩ := hV
    refine ⟨c*d, mul_ne_zero hc hd, Polynomial.C d * A + Polynomial.C c * B, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA, hB, map_mul]
    ring
  | monomial n k =>
    obtain ⟨⟨a, d⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) k
    have hd : (d : R) ≠ 0 := nonZeroDivisors.ne_zero d.property
    have hk : algebraMap R (FractionRing R) a =
        algebraMap R (FractionRing R) (d : R) * k := by
      simpa [mul_comm] using h.symm
    refine ⟨d, hd, Polynomial.monomial n a, ?_⟩
    simp only [Polynomial.map_monomial, Polynomial.C_mul_monomial, hk]

set_option maxHeartbeats 800000 in
private theorem notCoprime {ι : Type} (p q : MvPolynomial ι ℝ) (e : ι → ℝ)
    (hp : IsHyperbolic p e) (hK : hyperbolicityCone p e = hyperbolicityCone q e)
    (hproper : hyperbolicityCone p e ≠ Set.univ) :
    ¬ IsCoprime
      ((line e p).map (algebraMap (MvPolynomial ι ℝ) (FractionRing (MvPolynomial ι ℝ))))
      ((line e q).map (algebraMap (MvPolynomial ι ℝ) (FractionRing (MvPolynomial ι ℝ)))) := by
  classical
  let R := MvPolynomial ι ℝ
  let f := algebraMap R (FractionRing R)
  rintro ⟨U, V, hUV⟩
  obtain ⟨c, hc, A, hA⟩ := clearDen (R := R) U
  obtain ⟨d, hd, B, hB⟩ := clearDen (R := R) V
  change A.map f = Polynomial.C (f c) * U at hA
  change B.map f = Polynomial.C (f d) * V at hB
  change U * (line e p).map f + V * (line e q).map f = 1 at hUV
  have hbez : (Polynomial.C d * A) * line e p + (Polynomial.C c * B) * line e q =
      Polynomial.C (c*d) := by
    apply Polynomial.map_injective f (IsFractionRing.injective R (FractionRing R))
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA, hB, map_mul]
    linear_combination (Polynomial.C (f c) * Polynomial.C (f d)) * hUV
  have hvan (x : ι → ℝ) (hex : ∃ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0) :
      MvPolynomial.eval x (c*d) = 0 := by
    obtain ⟨t, ht, hq⟩ := commonRoot p q e x hp hK hex
    let E : Polynomial R →+* ℂ :=
      (Polynomial.aeval t).toRingHom.comp (Polynomial.mapRingHom (MvPolynomial.eval x))
    have hs (g : MvPolynomial ι ℝ) :
        E (line e g) = Polynomial.aeval t (linePolynomial g e x) := by
      change Polynomial.aeval t ((line e g).map (MvPolynomial.eval x)) = _
      rw [specialize]
    have hz : E (Polynomial.C (c*d)) = 0 := by
      rw [← hbez, map_add, map_mul, hs p, ht, mul_zero, map_mul, hs q, hq, mul_zero, add_zero]
    change Polynomial.aeval t ((Polynomial.C (c*d)).map (MvPolynomial.eval x)) = 0 at hz
    rw [Polynomial.map_C, Polynomial.aeval_C] at hz
    change ((MvPolynomial.eval x (c*d) : ℝ) : ℂ) = 0 at hz
    exact_mod_cast hz
  -- Off the zero set of the denominator every specialized line must be constant.
  -- Multiplying each higher coefficient by the denominator removes this exception.
  have hhigh (n : ℕ) : (line e p).coeff (n+1) = 0 := by
    have hprod : (c*d) * (line e p).coeff (n+1) = 0 := by
      apply MvPolynomial.funext_set (fun _ : ι => (Set.univ : Set ℝ))
        (fun _ => Set.infinite_univ)
      intro x _
      rw [map_mul, map_zero]
      by_cases hx : MvPolynomial.eval x (c*d) = 0
      · rw [hx, zero_mul]
      · apply mul_eq_zero.mpr
        right
        let g := (linePolynomial p e x).map (algebraMap ℝ ℂ)
        have hnat : g.natDegree = 0 := by
          by_contra hdeg
          have hpos : 0 < g.natDegree := Nat.pos_of_ne_zero hdeg
          obtain ⟨t, ht⟩ : ∃ t : ℂ, g.IsRoot t := by
            first
            | exact IsAlgClosed.exists_root g hdeg
            | exact Complex.exists_root g hdeg
            | exact (IsAlgClosed.splits g).exists_eval_eq_zero hdeg
            | apply IsAlgClosed.exists_root <;>
                first | exact hpos | exact (Polynomial.degree_pos_of_natDegree_pos hpos).ne'
            | exact?
          apply hx
          apply hvan x
          refine ⟨t, ?_⟩
          simpa only [g, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using ht
        have hz : g.coeff (n+1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hnat]; omega)
        change ((linePolynomial p e x).map (algebraMap ℝ ℂ)).coeff (n+1) = 0 at hz
        rw [Polynomial.coeff_map] at hz
        change (((linePolynomial p e x).coeff (n+1) : ℝ) : ℂ) = 0 at hz
        have hz' : (linePolynomial p e x).coeff (n+1) = 0 := by exact_mod_cast hz
        rw [← specialize e x p, Polynomial.coeff_map] at hz'
        exact hz'
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hc hd)
  obtain ⟨a, ha⟩ : ∃ a : R, line e p = Polynomial.C a := by
    refine ⟨(line e p).coeff 0, ?_⟩
    apply Polynomial.ext
    intro n
    cases n with
    | zero => simp
    | succ n => simpa [Polynomial.coeff_C] using hhigh n
  apply hproper
  apply Set.ext
  intro x
  constructor
  · exact fun _ => Set.mem_univ _
  · intro _ t ht
    have hx : linePolynomial p e x = Polynomial.C (MvPolynomial.eval x a) := by
      rw [← specialize e x p, ha, Polynomial.map_C]
    have hi := hp.2.2 x Complex.I (by simpa only [hx, Polynomial.aeval_C] using ht)
    simp at hi

private noncomputable def twist {ι : Type} (e : ι → ℝ) :
    Polynomial (MvPolynomial ι ℝ) →+* Polynomial (MvPolynomial ι ℝ) :=
  Polynomial.eval₂RingHom (line e) Polynomial.X

private theorem line_C {ι : Type} (e : ι → ℝ) (r : ℝ) :
    line e (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by simp [line]

private theorem line_X {ι : Type} (e : ι → ℝ) (i : ι) :
    line e (MvPolynomial.X i) =
      Polynomial.C (MvPolynomial.C (e i)) * Polynomial.X -
        Polynomial.C (MvPolynomial.X i) := by simp [line]

private theorem twist_C {ι : Type} (e : ι → ℝ) (a : MvPolynomial ι ℝ) :
    twist e (Polynomial.C a) = line e a := by simp [twist]

private theorem twist_X {ι : Type} (e : ι → ℝ) :
    twist e Polynomial.X = Polynomial.X := by simp [twist]

private theorem twist_line {ι : Type} (e : ι → ℝ) (p : MvPolynomial ι ℝ) :
    twist e (line e p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [line_C, twist_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hi : twist e (line e (MvPolynomial.X i)) = Polynomial.C (MvPolynomial.X i) := by
      simp only [line_X, map_sub, map_mul, twist_C, twist_X, line_C]
      ring
    simp only [map_mul, hp, hi]

private theorem twist_twice {ι : Type} (e : ι → ℝ) (D : Polynomial (MvPolynomial ι ℝ)) :
    twist e (twist e D) = D := by
  induction D using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, twist_C, twist_X, twist_line]

private theorem line_irreducible {ι : Type} (e : ι → ℝ) {p : MvPolynomial ι ℝ}
    (hp : Irreducible p) : Irreducible (line e p) := by
  classical
  have hC : Irreducible (Polynomial.C p) := (Polynomial.prime_C_iff.mpr hp.prime).irreducible
  refine ⟨?_, ?_⟩
  · intro hu
    apply hC.not_isUnit
    rw [← twist_line e p]
    exact hu.map (twist e)
  · intro a b hab
    have hc := congrArg (twist e) hab
    rw [twist_line, map_mul] at hc
    rcases hC.isUnit_or_isUnit hc with h | h
    · left
      simpa only [twist_twice] using h.map (twist e)
    · right
      simpa only [twist_twice] using h.map (twist e)

theorem dvd_of_equal_proper_cone {ι : Type} (p q : MvPolynomial ι ℝ) (e : ι → ℝ)
    (hp : Irreducible p) (hh : IsHyperbolic p e)
    (hproper : hyperbolicityCone p e ≠ Set.univ)
    (hK : hyperbolicityCone p e = hyperbolicityCone q e) : p ∣ q := by
  classical
  let R := MvPolynomial ι ℝ
  let F := FractionRing R
  let f := algebraMap R F
  let S := line e p
  let T := line e q
  have hn : ¬ IsCoprime (S.map f) (T.map f) := notCoprime p q e hh hK hproper
  have hS : Irreducible S := line_irreducible e hp
  have hnu : ¬ IsUnit (S.map f) := by
    rintro ⟨u, hu⟩
    apply hn
    refine ⟨(↑(u⁻¹) : Polynomial F), 0, ?_⟩
    simp [← hu]
  have hprim : S.IsPrimitive := by
    intro r hr
    obtain ⟨D, hD⟩ := hr
    rcases hS.isUnit_or_isUnit hD with h | h
    · simpa using h.map (Polynomial.evalRingHom (0 : R))
    · exfalso
      have hr0 : r ≠ 0 := by
        intro hz
        exact hS.ne_zero (by simpa [hz] using hD)
      have hf : f r ≠ 0 := by
        intro hz
        apply hr0
        apply IsFractionRing.injective R F
        change f r = f 0
        simpa only [map_zero] using hz
      apply hnu
      rw [hD, Polynomial.map_mul, Polynomial.map_C]
      exact ((isUnit_iff_ne_zero.mpr hf).map (Polynomial.C : F →+* Polynomial F)).mul
        (h.map (Polynomial.mapRingHom f))
  have hSf : Irreducible (S.map f) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hS
  have hdF : S.map f ∣ T.map f := by
    by_contra h
    exact hn (hSf.isRelPrime_iff_not_dvd.mpr h).isCoprime
  have hd : S ∣ T := hprim.dvd_of_fraction_map_dvd_fraction_map (K := F) hdF
  have hc := map_dvd (twist e) hd
  change twist e (line e p) ∣ twist e (line e q) at hc
  rw [twist_line, twist_line] at hc
  simpa using (Polynomial.C_dvd_iff_dvd_coeff p (Polynomial.C q)).mp hc 0

/-- An irreducible hyperbolic polynomial with a proper cone cannot require a
finite intersection of strictly larger polynomial cones at the same direction.
One block is exact and its defining polynomial is divisible by `p`. -/
theorem one_exact_block {ι β : Type} [Fintype β]
    (p : MvPolynomial ι ℝ) (q : β → MvPolynomial ι ℝ) (e : ι → ℝ)
    (hp : Irreducible p) (hh : IsHyperbolic p e)
    (hproper : hyperbolicityCone p e ≠ Set.univ)
    (hcover : ∀ x, x ∈ hyperbolicityCone p e ↔ ∀ i, x ∈ hyperbolicityCone (q i) e) :
    ∃ i, p ∣ q i ∧ hyperbolicityCone (q i) e = hyperbolicityCone p e := by
  classical
  have hK : hyperbolicityCone p e = hyperbolicityCone (∏ i, q i) e := by
    apply Set.ext
    intro x
    rw [hcover x]
    constructor
    · intro h t ht
      let E : MvPolynomial ι ℝ →+* ℂ :=
        (Polynomial.aeval t).toRingHom.comp (MvPolynomial.eval₂Hom Polynomial.C
          (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)))
      change E (∏ i, q i) = 0 at ht
      rw [map_prod] at ht
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp ht
      exact h i t hi
    · intro h i
      exact faceCone_subset_of_dvd e (Finset.dvd_prod_of_mem q (Finset.mem_univ i)) h
  have hd := dvd_of_equal_proper_cone p (∏ i, q i) e hp hh hproper hK
  have hit (s : Finset β) (hs : p ∣ ∏ i ∈ s, q i) : ∃ i, p ∣ q i := by
    induction s using Finset.induction_on with
    | empty =>
      have h1 : p ∣ 1 := by simpa using hs
      apply False.elim
      apply hp.not_isUnit
      first | exact isUnit_of_dvd_one h1 | exact isUnit_iff_dvd_one.mpr h1 | simpa using h1
    | insert i s hi ih =>
      rw [Finset.prod_insert hi] at hs
      rcases hp.prime.dvd_or_dvd hs with h | h
      · exact ⟨i, h⟩
      · exact ih h
  obtain ⟨i, hi⟩ := hit Finset.univ hd
  refine ⟨i, hi, Set.Subset.antisymm (faceCone_subset_of_dvd e hi) ?_⟩
  intro x hx
  exact (hcover x).1 hx i

end IrreducibleConeBlocks
```

```lean
open MvPolynomial Filter
open scoped Polynomial

set_option maxHeartbeats 1600000 in
theorem isCoordinate_of_asymptotically_transverse_curves {m : ℕ}
    (F : MvPolynomial (Fin (m + 1)) ℂ)
    (e : (MvPolynomial (Fin (m + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ]
      MvPolynomial (Fin m) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hsec : ∀ s, e (Ideal.Quotient.mk (Ideal.span {F}) (b s)) = s)
    (hcurve : ∀ s : MvPolynomial (Fin m) ℂ, s ≠ 0 →
      ∃ c : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] ℂ[X],
        c (b s) ≠ 0 ∧ (c (b s)).natDegree < (c F).natDegree) :
    IsCoordinate (m + 1) F := by
  classical
  let B := MvPolynomial (Fin m) ℂ
  let R := MvPolynomial (Fin (m + 1)) ℂ
  let Cur := R →ₐ[ℂ] ℂ[X]
  let Good (c : Cur) (s : B) : Prop :=
    c (b s) ≠ 0 ∧ (c (b s)).natDegree < (c F).natDegree

  -- A curve passing the product test passes both factor tests.
  have splitGood (s t : B) (c : Cur) (H : Good c (s * t)) :
      Good c s ∧ Good c t := by
    change c (b (s * t)) ≠ 0 ∧ _ at H
    obtain ⟨hn, hd⟩ := H
    simp only [map_mul] at hn hd
    have hs : c (b s) ≠ 0 := fun h => hn (by rw [h, zero_mul])
    have ht : c (b t) ≠ 0 := fun h => hn (by rw [h, mul_zero])
    rw [Polynomial.natDegree_mul hs ht] at hd
    exact ⟨⟨hs, by omega⟩, ⟨ht, by omega⟩⟩
  have gather (S : Finset {u : B // u ≠ 0}) :
      ∃ t : B, t ≠ 0 ∧ ∀ c : Cur, Good c t → ∀ a ∈ S, Good c a.val := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp⟩
    | @insert a S _ ih =>
      obtain ⟨t, ht, H⟩ := ih
      refine ⟨a.val * t, mul_ne_zero a.property ht, ?_⟩
      intro c h s hs
      obtain ⟨ha', ht'⟩ := splitGood _ _ c h
      rcases Finset.mem_insert.mp hs with he | he
      · subst s
        exact ha'
      · exact H c ht' s he
  have maps (S : Finset {u : B // u ≠ 0}) :
      ∃ c : Cur, ∀ a ∈ S, Good c a.val := by
    obtain ⟨t, ht, H⟩ := gather S
    obtain ⟨c, hc⟩ := hcurve t ht
    exact ⟨c, H c hc⟩
  choose c hc using maps
  let L : Filter (Finset {u : B // u ≠ 0}) := atTop
  have good (s : B) (hs : s ≠ 0) : ∀ᶠ I in L, Good (c I) s := by
    let a : {u : B // u ≠ 0} := ⟨s, hs⟩
    exact Filter.eventually_atTop.2
      ⟨{a}, fun I hI => hc I a (hI (Finset.mem_singleton_self a))⟩
  let D (I : Finset {u : B // u ≠ 0}) (r : R) := ((c I) r).natDegree
  have fpos : ∀ᶠ I in L, 0 < D I F := by
    filter_upwards [good 1 one_ne_zero] with I h
    exact lt_of_le_of_lt (Nat.zero_le _) h.2
  have small (s : B) : ∀ᶠ I in L, D I (b s) < D I F := by
    by_cases hs : s = 0
    · subst s
      simpa only [D, map_zero, Polynomial.natDegree_zero] using fpos
    · filter_upwards [good s hs] with I h
      exact h.2

  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have eC (s : B) : E (Polynomial.C s) = b s := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have eX : E Polynomial.X = F := by simp [E, Polynomial.eval₂AlgHom_apply]
  have multiple (x : R) (hx : x ≠ 0) : ∃ p : B[X], p ≠ 0 ∧ x ∣ E p := by
    by_contra hn
    have kill (p : B[X]) (hp : x ∣ E p) : p = 0 := by
      by_contra h
      exact hn ⟨p, h, hp⟩
    let J := Polynomial.eval₂AlgHom E x (fun _ => Commute.all _ _)
    have jC (p : B[X]) : J (Polynomial.C p) = E p := by
      simp [J, Polynomial.eval₂AlgHom_apply]
    have jX : J Polynomial.X = x := by simp [J, Polynomial.eval₂AlgHom_apply]
    have vanish (p : (B[X])[X]) (hp : J p = 0) : p.coeff 0 = 0 := by
      apply kill
      refine ⟨-J p.divX, ?_⟩
      have h := congrArg J (Polynomial.X_mul_divX_add p)
      rw [map_add, map_mul, jX, jC, hp] at h
      linear_combination h
    have kerJ (p : (B[X])[X]) : J p = 0 → p = 0 := by
      refine Polynomial.recOnHorner (M := fun t => J t = 0 → t = 0) p
        (fun _ => rfl) ?_ ?_
      · intro t a ht ha _ hz
        exact (ha (by simpa [ht] using vanish (t + Polynomial.C a) hz)).elim
      · intro t _ ih hz
        rw [map_mul, jX] at hz
        rw [ih ((mul_eq_zero.mp hz).resolve_right hx), zero_mul]
    have hinj : Function.Injective J := by
      intro p q hpq
      apply sub_eq_zero.mp
      apply kerJ
      exact (map_sub J.toRingHom p q).trans (sub_eq_zero.mpr hpq)
    let a := (finSuccEquiv ℂ (m + 1)).trans (Polynomial.mapAlgEquiv (finSuccEquiv ℂ m))
    let g := J.comp a.toAlgHom
    have he : aeval (fun i : Fin (m + 2) => g (X i)) = g := by
      apply MvPolynomial.algHom_ext
      intro i
      exact MvPolynomial.aeval_X _ _
    have hi : Function.Injective (aeval (fun i : Fin (m + 2) => g (X i)) :
        MvPolynomial (Fin (m + 2)) ℂ →ₐ[ℂ] R) := by
      rw [he]
      exact hinj.comp a.injective
    have hai : AlgebraicIndependent ℂ (fun i : Fin (m + 2) => g (X i)) := hi
    have hh := hai.cardinalMk_le_trdeg
    have hdim : Algebra.trdeg ℂ R = Cardinal.mk (Fin (m + 1)) :=
      (IsTranscendenceBasis.mvPolynomial (Fin (m + 1)) ℂ).cardinalMk_eq_trdeg.symm
    change Cardinal.mk (Fin (m + 2)) ≤ Algebra.trdeg ℂ R at hh
    simp only [hdim, Cardinal.mk_fin] at hh
    have : m + 2 ≤ m + 1 := by exact_mod_cast hh
    omega

  -- The lowest nonzero coefficient cannot be cancelled by a multiple of c(F).
  let Detect (p : B[X]) : Prop :=
    ∃ d : ℕ, ∀ᶠ I in L, (p ≠ 0 → c I (E p) ≠ 0) ∧ D I (E p) < d * D I F
  have detect (p : B[X]) : Detect p := by
    refine Polynomial.recOnHorner (M := Detect) p ?_ ?_ ?_
    · refine ⟨1, ?_⟩
      filter_upwards [fpos] with I hf
      exact ⟨fun h => (h rfl).elim, by simpa [D] using hf⟩
    · intro t a ht ha ih
      obtain ⟨d, hd⟩ := ih
      have hdiv : E t = F * E t.divX := calc
        E t = E (Polynomial.X * t.divX + Polynomial.C (t.coeff 0)) :=
          congrArg E (Polynomial.X_mul_divX_add t).symm
        _ = _ := by simp only [map_add, map_mul, eX, ht, map_zero, add_zero]
      refine ⟨d + 1, ?_⟩
      filter_upwards [hd, good a ha] with I h H
      constructor
      · intro _ hz
        have hsum : c I F * c I (E t.divX) + c I (b a) = 0 := by
          simpa only [map_add, eC, hdiv, map_mul] using hz
        have hv : c I F ∣ c I (b a) := ⟨-c I (E t.divX), by linear_combination hsum⟩
        exact (Nat.not_le_of_lt H.2) (Polynomial.natDegree_le_of_dvd hv H.1)
      · have hh : D I (E (t + Polynomial.C a)) ≤ max (D I (E t)) (D I (b a)) := by
          simp only [D, map_add, eC]
          apply Polynomial.natDegree_add_le
        have hs : D I (b a) < D I F := H.2
        have ht' := h.2
        rw [Nat.succ_mul]
        omega
    · intro t _ ih
      obtain ⟨d, hd⟩ := ih
      refine ⟨d + 1, ?_⟩
      filter_upwards [hd, fpos] with I h hf
      have hn : c I F ≠ 0 := by intro hz; simp [D, hz] at hf
      constructor
      · intro hp
        have ht : t ≠ 0 := fun z => hp (by rw [z, zero_mul])
        simpa only [map_mul, eX] using mul_ne_zero (h.1 ht) hn
      · have hh : D I (E (t * Polynomial.X)) ≤ D I (E t) + D I F := by
          simp only [D, map_mul, eX]
          apply Polynomial.natDegree_mul_le
        have ht' := h.2
        rw [Nat.succ_mul]
        omega

  have control (r : R) (hr : r ≠ 0) :
      ∃ d : ℕ, ∀ᶠ I in L, c I r ≠ 0 ∧ D I r < d * D I F := by
    obtain ⟨p, hp, hv⟩ := multiple r hr
    obtain ⟨d, hd⟩ := detect p
    refine ⟨d, ?_⟩
    filter_upwards [hd] with I h
    have hn := h.1 hp
    have hw := map_dvd (c I) hv
    refine ⟨?_, lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd hw hn) h.2⟩
    intro hz
    obtain ⟨v, hval⟩ := hw
    exact hn (by rw [hval, hz, zero_mul])

  let Bound (r : R) (d : ℕ) : Prop :=
    ∀ᶠ I in L, D I r < (d + 1) * D I F
  have bounded (r : R) : ∃ d, Bound r d := by
    by_cases hr : r = 0
    · subst r
      exact ⟨0, by simpa [Bound, D] using fpos⟩
    obtain ⟨d, hd⟩ := control r hr
    refine ⟨d, ?_⟩
    filter_upwards [hd] with I h
    have hh := h.2
    rw [Nat.succ_mul]
    omega
  let pole (r : R) := Nat.find (bounded r)
  have spec (r : R) : Bound r (pole r) := Nat.find_spec (bounded r)
  have least (r : R) (d : ℕ) (h : Bound r d) : pole r ≤ d := Nat.find_min' (bounded r) h
  apply Problem.isCoordinate_of_poleDescent F e b hsec pole
  · intro r s
    apply least
    filter_upwards [spec r, small s] with I hr hs
    have hh : D I (r - b s) ≤ max (D I r) (D I (b s)) := by
      simp only [D, map_sub]
      apply Polynomial.natDegree_sub_le
    have hle : D I F ≤ (pole r + 1) * D I F := by rw [Nat.succ_mul]; omega
    exact lt_of_le_of_lt hh (max_lt_iff.mpr ⟨hr, lt_of_lt_of_le hs hle⟩)
  · intro q hq
    obtain ⟨d₀, hd⟩ := control q hq
    have H : ∀ᶠ I in L, D I F + D I q < (pole (F * q) + 1) * D I F := by
      filter_upwards [spec (F * q), hd, fpos] with I hi h hf
      have hn : c I F ≠ 0 := by intro hz; simp [D, hz] at hf
      have heq : D I (F * q) = D I F + D I q := by
        simp only [D, map_mul, Polynomial.natDegree_mul hn h.1]
      rwa [← heq]
    cases he : pole (F * q) with
    | zero =>
      rw [he, zero_add] at H
      obtain ⟨I, hi⟩ := H.exists
      rw [one_mul] at hi
      omega
    | succ d =>
      apply Nat.lt_succ_of_le
      apply least
      filter_upwards [H] with I hi
      rw [he, Nat.succ_mul] at hi
      omega
```

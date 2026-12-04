```lean
open scoped Polynomial

theorem chart_adic_approx {A R : Type*} [CommRing A] [CommRing R]
    (E : A[X] →+* R)
    (hres : ∀ r : R, ∃ a : A, E Polynomial.X ∣ r - E (Polynomial.C a))
    (m : ℕ) (r : R) :
    ∃ p : A[X], E Polynomial.X ^ m ∣ r - E p := by
  induction m generalizing r with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨p, z, hz⟩ := ih r
    obtain ⟨a, w, hw⟩ := hres z
    refine ⟨p + Polynomial.X ^ m * Polynomial.C a, w, ?_⟩
    rw [map_add, map_mul, map_pow, pow_succ]
    linear_combination hz + (E Polynomial.X) ^ m * hw

theorem chart_adic_reflect {A R : Type*} [CommRing A] [CommRing R] [IsDomain R]
    (E : A[X] →+* R) (hn : E Polynomial.X ≠ 0)
    (hfaith : ∀ a : A, E Polynomial.X ∣ E (Polynomial.C a) → a = 0)
    (m : ℕ) (p : A[X]) :
    E Polynomial.X ^ m ∣ E p ↔ Polynomial.X ^ m ∣ p := by
  constructor
  · induction m generalizing p with
    | zero => simp
    | succ m ih =>
      rintro ⟨z, hz⟩
      rw [pow_succ', mul_assoc] at hz
      have hp : E p = E Polynomial.X * E p.divX + E (Polynomial.C (p.coeff 0)) := by
        simpa only [map_add, map_mul] using (congrArg E (Polynomial.X_mul_divX_add p)).symm
      have hc : p.coeff 0 = 0 := by
        apply hfaith
        refine ⟨E Polynomial.X ^ m * z - E p.divX, ?_⟩
        linear_combination hz - hp
      have hp' : Polynomial.X * p.divX = p := by
        simpa only [hc, map_zero, add_zero] using Polynomial.X_mul_divX_add p
      have he : E Polynomial.X * E p.divX = E Polynomial.X * (E Polynomial.X ^ m * z) := by
        rw [← map_mul, hp', hz]
      obtain ⟨u, hu⟩ := ih p.divX ⟨z, mul_left_cancel₀ hn he⟩
      exact ⟨u, by rw [← hp', hu, pow_succ', mul_assoc]⟩
  · rintro ⟨q, rfl⟩
    exact ⟨E q, by rw [map_mul, map_pow]⟩

theorem chart_adic_separated {S : Type*} [CommRing S] [IsDomain S] [IsNoetherianRing S]
    (t : S) (ht : ¬ IsUnit t) (z : S) (hz : ∀ m : ℕ, t ^ m ∣ z) : z = 0 := by
  by_cases ht0 : t = 0
  · simpa [ht0] using hz 1
  by_contra hn
  let M : Set (Ideal S) :=
    {I | ∃ a : S, a ≠ 0 ∧ (∀ m : ℕ, t ^ m ∣ a) ∧ Ideal.span {a} = I}
  obtain ⟨J, ⟨a, ha, hall, rfl⟩, hmax⟩ :=
    (wellFounded_gt : WellFounded ((· > ·) : Ideal S → Ideal S → Prop)).has_min M
      ⟨Ideal.span {z}, z, hn, hz, rfl⟩
  obtain ⟨b, hb⟩ : t ∣ a := by simpa using hall 1
  have hbn : b ≠ 0 := fun h => ha (by rw [hb, h, mul_zero])
  have hbpow (m : ℕ) : t ^ m ∣ b := by
    obtain ⟨w, hw⟩ := hall (m + 1)
    rw [hb, pow_succ', mul_assoc] at hw
    exact ⟨w, mul_left_cancel₀ ht0 hw⟩
  apply hmax (Ideal.span {b}) ⟨b, hbn, hbpow, rfl⟩
  apply lt_of_le_not_ge
  · apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    exact Ideal.mem_span_singleton.mpr ⟨t, hb.trans (mul_comm t b)⟩
  · intro h
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (h (Ideal.subset_span (Set.mem_singleton b)))
    have e : b * 1 = b * (t * u) := calc
      b * 1 = b := mul_one _
      _ = a * u := hu
      _ = b * (t * u) := by rw [hb]; ring
    exact ht (isUnit_of_dvd_one ⟨u, mul_left_cancel₀ hbn e⟩)

theorem chart_adic_test {A R S : Type*} [CommRing A] [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [IsNoetherianRing S]
    (E : A[X] →+* R) (hn : E Polynomial.X ≠ 0)
    (hres : ∀ r : R, ∃ a : A, E Polynomial.X ∣ r - E (Polynomial.C a))
    (hfaith : ∀ a : A, E Polynomial.X ∣ E (Polynomial.C a) → a = 0)
    (q : A[X] →+* S) (ht : ¬ IsUnit (q Polynomial.X))
    (d p : A[X]) (hd : q d = 0) (hp : E d ∣ E p) : q p = 0 := by
  obtain ⟨r, hr⟩ := hp
  apply chart_adic_separated (q Polynomial.X) ht
  intro m
  obtain ⟨v, w, hw⟩ := chart_adic_approx E hres m r
  have he : E Polynomial.X ^ m ∣ E (p - d * v) := by
    refine ⟨E d * w, ?_⟩
    rw [map_sub, map_mul, hr, ← mul_sub, hw, mul_left_comm]
  obtain ⟨z, hz⟩ := (chart_adic_reflect E hn hfaith m _).mp he
  exact ⟨q z, by
    simpa only [map_sub, map_mul, hd, zero_mul, sub_zero, map_pow] using congrArg q hz⟩

theorem chart_adic_dvd_iff {A R : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing R] [IsDomain R]
    (E : A[X] →+* R) (hn : E Polynomial.X ≠ 0)
    (hres : ∀ r : R, ∃ a : A, E Polynomial.X ∣ r - E (Polynomial.C a))
    (hfaith : ∀ a : A, E Polynomial.X ∣ E (Polynomial.C a) → a = 0)
    (d : A[X]) (hd : Prime d) (h0 : ¬ IsUnit (d.eval 0)) (p : A[X]) :
    E d ∣ E p ↔ d ∣ p := by
  let I := Ideal.span {d}
  let q := Ideal.Quotient.mk I
  letI : I.IsPrime := (Ideal.span_singleton_prime hd.ne_zero).mpr hd
  have hqd : q d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton d))
  have ht : ¬ IsUnit (q Polynomial.X) := by
    intro hu
    obtain ⟨w, hw⟩ : q Polynomial.X ∣ 1 := hu.dvd
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective w
    have he : q 1 = q (Polynomial.X * v) := by
      simpa only [map_one, map_mul] using hw
    obtain ⟨u, h⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
    exact h0 (isUnit_of_dvd_one ⟨u.eval 0, by
      simpa using congrArg (Polynomial.eval (0 : A)) h⟩)
  constructor
  · intro hp
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (chart_adic_test E hn hres hfaith q ht d p hqd hp))
  · rintro ⟨u, rfl⟩
    exact ⟨E u, map_mul E _ _⟩

theorem chart_adic_cancel_list {A R : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing R] [IsDomain R]
    (E : A[X] →+* R) (hn : E Polynomial.X ≠ 0)
    (hres : ∀ r : R, ∃ a : A, E Polynomial.X ∣ r - E (Polynomial.C a))
    (hfaith : ∀ a : A, E Polynomial.X ∣ E (Polynomial.C a) → a = 0)
    (l : List A[X]) (hl : ∀ d ∈ l, Prime d ∧ ¬ IsUnit (d.eval 0))
    (r : R) (h : ∃ p, E p = E l.prod * r) : ∃ p, E p = r := by
  have hinj : Function.Injective E := by
    apply (injective_iff_map_eq_zero E).2
    intro p hp
    apply chart_adic_separated Polynomial.X (by
      simpa using Polynomial.not_isUnit_X_sub_C (0 : A))
    intro m
    apply (chart_adic_reflect E hn hfaith m p).mp
    rw [hp]
    exact dvd_zero _
  induction l with
  | nil => simpa using h
  | cons d l ih =>
    obtain ⟨hd, h0⟩ := hl d (by simp)
    have hne : E d ≠ 0 := fun hz => hd.ne_zero (hinj (hz.trans (map_zero E).symm))
    apply ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    obtain ⟨p, hp⟩ := h
    rw [List.prod_cons, map_mul, mul_assoc] at hp
    obtain ⟨v, hv⟩ := (chart_adic_dvd_iff E hn hres hfaith d hd h0 p).mp ⟨_, hp⟩
    rw [hv, map_mul] at hp
    exact ⟨v, mul_left_cancel₀ hne hp⟩

theorem chart_section_residues {k A R : Type*} [CommRing k] [CommRing A] [CommRing R]
    [Algebra k A] [Algebra k R] (F : R)
    (e : (R ⧸ Ideal.span {F}) ≃ₐ[k] A) (b : A →ₐ[k] R)
    (hs : ∀ a, e (Ideal.Quotient.mk (Ideal.span {F}) (b a)) = a) :
    (∀ r : R, ∃ a : A, F ∣ r - b a) ∧ (∀ a : A, F ∣ b a → a = 0) := by
  let q := Ideal.Quotient.mk (Ideal.span {F})
  constructor
  · intro r
    refine ⟨e (q r), Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (e.injective ?_))⟩
    exact (hs _).symm
  · intro a ha
    have hz : q (b a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ha)
    calc
      a = e (q (b a)) := (hs a).symm
      _ = 0 := by rw [hz, map_zero]

open MvPolynomial

theorem isCoordinate_of_denominators_meeting_fiber {m : ℕ}
    (F : MvPolynomial (Fin (m + 1)) ℂ)
    (e : (MvPolynomial (Fin (m + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hs : ∀ a, e (Ideal.Quotient.mk (Ideal.span {F}) (b a)) = a)
    (l : List ((MvPolynomial (Fin m) ℂ)[X]))
    (hl : ∀ d ∈ l, Irreducible d ∧ ¬ IsUnit (d.eval 0))
    (hinv : ∀ i : Fin (m + 1),
      (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)) l.prod * X i ∈
        (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)).range) :
    IsCoordinate (m + 1) F := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have hX : E Polynomial.X = F := by simp [E, Polynomial.eval₂AlgHom_apply]
  have hC (a) : E (Polynomial.C a) = b a := by simp [E, Polynomial.eval₂AlgHom_apply]
  have hF : F ≠ 0 := by
    have hd := Problem.quotientPolynomial_totalDegree_pos (n := m + 1) (by omega) (F := F) ⟨e⟩
    intro hz
    simp [hz] at hd
  obtain ⟨hres, hfaith⟩ := chart_section_residues F e b hs
  have hc := chart_adic_cancel_list E.toRingHom (by exact hX ▸ hF)
    (by simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hX, hC] using hres)
    (by simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hX, hC] using hfaith)
    l (fun d hd => ⟨(hl d hd).1.prime, (hl d hd).2⟩)
  apply Problem.isCoordinate_of_single_chart F b []
  · simp
  · intro i
    simp only [List.map_nil, List.prod_nil, one_mul]
    obtain ⟨p, hp⟩ := hc (X i) (hinv i)
    exact ⟨p, hp⟩

theorem chart_adic_graph_injective {A R : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [CommRing R] [IsDomain R]
    (E : A[X] →+* R) (hn : E Polynomial.X ≠ 0)
    (hres : ∀ r : R, ∃ a : A, E Polynomial.X ∣ r - E (Polynomial.C a))
    (hfaith : ∀ a : A, E Polynomial.X ∣ E (Polynomial.C a) → a = 0)
    (a : A) (ha : ¬ IsUnit a) :
    Function.Injective ((Ideal.Quotient.mk (Ideal.span {E (Polynomial.X - Polynomial.C a)})).comp
      (E.comp Polynomial.C)) := by
  intro u v huv
  have hm : E (Polynomial.C u) - E (Polynomial.C v) ∈
      Ideal.span {E (Polynomial.X - Polynomial.C a)} := Ideal.Quotient.eq.mp huv
  have hp : E (Polynomial.X - Polynomial.C a) ∣ E (Polynomial.C (u - v)) := by
    rw [map_sub Polynomial.C, map_sub E (Polynomial.C u) (Polynomial.C v)]
    exact Ideal.mem_span_singleton.mp hm
  have hh := chart_adic_test E hn hres hfaith (Polynomial.evalRingHom a)
    (by simpa using ha) (Polynomial.X - Polynomial.C a) (Polynomial.C (u - v)) (by simp) hp
  exact sub_eq_zero.mp (by simpa using hh)

theorem chart_adic_truncation {k A R : Type*} [CommRing k] [CommRing A] [CommRing R]
    [Algebra k A] [Algebra k R] [IsDomain R]
    (E : A[X] →ₐ[k] R) (hn : E Polynomial.X ≠ 0)
    (hres : ∀ r : R, ∃ a : A, E Polynomial.X ∣ r - E (Polynomial.C a))
    (hfaith : ∀ a : A, E Polynomial.X ∣ E (Polynomial.C a) → a = 0)
    (m : ℕ) :
    ∃ e : (A[X] ⧸ Ideal.span {(Polynomial.X : A[X]) ^ m}) ≃ₐ[k]
        (R ⧸ Ideal.span {E Polynomial.X ^ m}),
      ∀ p : A[X], e (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (E p) := by
  let I : Ideal A[X] := Ideal.span {Polynomial.X ^ m}
  let J : Ideal R := Ideal.span {E Polynomial.X ^ m}
  let q := Ideal.Quotient.mkₐ k J
  have hzero (p : A[X]) : q (E p) = 0 ↔ p ∈ I := by
    change Ideal.Quotient.mk J (E p) = 0 ↔ _
    exact Ideal.Quotient.eq_zero_iff_mem.trans (Ideal.mem_span_singleton.trans
      ((chart_adic_reflect E.toRingHom hn hfaith m p).trans Ideal.mem_span_singleton.symm))
  let f := Ideal.Quotient.liftₐ I (q.comp E) (fun p hp => (hzero p).mpr hp)
  have fe (p : A[X]) : f (Ideal.Quotient.mk I p) = q (E p) :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I (q.comp E) (fun p hp => (hzero p).mpr hp)) p
  have hinj : Function.Injective f := by
    intro x y he
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [fe, fe] at he
    apply Ideal.Quotient.eq.mpr
    apply (hzero _).mp
    rw [map_sub, map_sub, he, sub_self]
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hp⟩ := chart_adic_approx E.toRingHom hres m r
    refine ⟨Ideal.Quotient.mk I p, (fe p).trans ?_⟩
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hp)).symm
  exact ⟨AlgEquiv.ofBijective f ⟨hinj, hsurj⟩, fe⟩
```

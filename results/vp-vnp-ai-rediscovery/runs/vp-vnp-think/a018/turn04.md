```lean
namespace ScalarObstruction

theorem mapRun {R S V : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {p : MvPolynomial V R} {s : ℕ} (h : Computes p s) :
    Computes (MvPolynomial.map φ p) s := by
  obtain ⟨l, hl, o, ho, he⟩ := h
  refine ⟨fun t => MvPolynomial.map φ (l t), ?_, o, ho,
    congrArg (MvPolynomial.map φ) he⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl ⟨v, by simp [hv]⟩
  · exact Or.inr (Or.inl ⟨φ a, by simp [ha]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [h]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [h]⟩))

set_option maxHeartbeats 1600000 in
theorem specializeRun {B K L V : Type} [Field B] [Field K] [Field L]
    [Algebra B L] [Algebra B K]
    (receive : ∀ (E : Type) [Field E] [Algebra B E] [Algebra.IsAlgebraic B E],
      Nonempty (E →ₐ[B] K))
    (p : MvPolynomial V B) (s : ℕ)
    (h : Computes (MvPolynomial.map (algebraMap B L) p) s) :
    Computes (MvPolynomial.map (algebraMap B K) p) s := by
  classical
  obtain ⟨l, hl, o, ho, he⟩ := h
  let c (i : Fin s) : L :=
    if h : ∃ a : L, l i.val = C a then h.choose else 0
  have hc (i : Fin s) (h : ∃ a : L, l i.val = C a) : l i.val = C (c i) := by
    simpa only [c, dif_pos h] using h.choose_spec
  let A : Subalgebra B L := Algebra.adjoin B (Set.range c)
  let u (i : Fin s) : A := ⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let ρ : A →+* L := A.val.toRingHom
  have hρu (i : Fin s) : ρ (u i) = c i := rfl
  let ι : MvPolynomial V A →+* MvPolynomial V L := MvPolynomial.map ρ
  have hρ : Function.Injective ρ := fun _ _ h => Subtype.ext h
  have hinj : Function.Injective ι := MvPolynomial.map_injective ρ hρ
  have pre (t : ℕ) : t < s → ∃ z : MvPolynomial V A, ι z = l t := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      rcases hl t ht with ⟨v, hv⟩ | hconst | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · exact ⟨X v, by simpa [ι] using hv.symm⟩
      · refine ⟨C (u ⟨t, ht⟩), ?_⟩
        simpa only [ι, MvPolynomial.map_C, hρu] using (hc ⟨t, ht⟩ hconst).symm
      · obtain ⟨x, hx⟩ := ih i hi (hi.trans ht)
        obtain ⟨y, hy⟩ := ih j hj (hj.trans ht)
        exact ⟨x + y, by rw [map_add, hx, hy, h]⟩
      · obtain ⟨x, hx⟩ := ih i hi (hi.trans ht)
        obtain ⟨y, hy⟩ := ih j hj (hj.trans ht)
        exact ⟨x * y, by rw [map_mul, hx, hy, h]⟩
  let z (t : ℕ) : MvPolynomial V A :=
    if ht : t < s then (pre t ht).choose else 0
  have hz (t : ℕ) (ht : t < s) : ι (z t) = l t := by
    simpa only [z, dif_pos ht] using (pre t ht).choose_spec
  have hA : Computes (MvPolynomial.map (algebraMap B A) p) s := by
    refine ⟨z, ?_, o, ho, ?_⟩
    · intro t ht
      rcases hl t ht with ⟨v, hv⟩ | hconst | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · refine Or.inl ⟨v, hinj ?_⟩
        rw [hz t ht]
        simpa [ι] using hv
      · refine Or.inr (Or.inl ⟨u ⟨t, ht⟩, hinj ?_⟩)
        rw [hz t ht]
        simpa only [ι, MvPolynomial.map_C, hρu] using hc ⟨t, ht⟩ hconst
      · refine Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, hinj ?_⟩))
        simpa only [map_add, hz t ht, hz i (hi.trans ht), hz j (hj.trans ht)] using h
      · refine Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, hinj ?_⟩))
        simpa only [map_mul, hz t ht, hz i (hi.trans ht), hz j (hj.trans ht)] using h
    · apply hinj
      rw [hz o ho, he]
      change MvPolynomial.map (algebraMap B L) p =
        MvPolynomial.map ρ (MvPolynomial.map (algebraMap B A) p)
      rw [MvPolynomial.map_map]
      rfl
  have hfg : A.FG := by
    refine ⟨Finset.univ.image c, ?_⟩
    simp [A]
  letI : Algebra.FiniteType B A := (Subalgebra.fg_iff_finiteType A).mp hfg
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  letI : m.IsMaximal := hm
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  have hpres : ∃ n : ℕ, ∃ f : MvPolynomial (Fin n) B →ₐ[B] (A ⧸ m),
      Function.Surjective f :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp inferInstance
  obtain ⟨n, f, hf⟩ := hpres
  have hcomp : f.toRingHom.comp MvPolynomial.C = algebraMap B (A ⧸ m) := by
    ext x
    exact f.commutes x
  have hint : (algebraMap B (A ⧸ m)).IsIntegral := by
    rw [← hcomp]
    exact comp_C_integral_of_surjective_of_isJacobsonRing f.toRingHom hf
  letI : Algebra.IsAlgebraic B (A ⧸ m) :=
    ⟨fun x => (show IsIntegral B x from hint x).isAlgebraic⟩
  let ψ : A →ₐ[B] K := (receive (A ⧸ m)).some.comp (Ideal.Quotient.mkₐ B m)
  have hre : ψ.toRingHom.comp (algebraMap B A) = algebraMap B K := by
    ext x
    exact ψ.commutes x
  simpa only [MvPolynomial.map_map, hre] using mapRun ψ.toRingHom hA

noncomputable def extend {B L : Type} [Field B] [Field L] (φ : B →+* L)
    (f : Family B) : Family L where
  vars := f.vars
  poly n := MvPolynomial.map φ (f.poly n)

theorem degree_map {B L V : Type} [Field B] [Field L]
    (φ : B →+* L) (p : MvPolynomial V B) :
    (MvPolynomial.map φ p).totalDegree = p.totalDegree := by
  classical
  have hs : (MvPolynomial.map φ p).support = p.support := by
    ext d
    have hc : (MvPolynomial.map φ p).coeff d = φ (p.coeff d) := by
      first
      | rfl
      | apply MvPolynomial.coeff_map
      | apply MvPolynomial.map_coeff
      | symm; apply MvPolynomial.map_coeff
      | exact?
      | induction p using MvPolynomial.induction_on' with
        | monomial u a =>
          by_cases hu : u = d
          · subst u
            simp [MvPolynomial.map_monomial]
          · simp [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, hu, Ne.symm hu]
        | add x y hx hy =>
          simp only [map_add, MvPolynomial.coeff_add, hx, hy]
    have hz : φ (p.coeff d) = 0 ↔ p.coeff d = 0 :=
      ⟨fun h => φ.injective (h.trans (map_zero φ).symm),
       fun h => by rw [h, map_zero]⟩
    simpa only [MvPolynomial.mem_support_iff, hc] using (not_congr hz)
  unfold MvPolynomial.totalDegree
  rw [hs]

theorem vp_extend {B L : Type} [Field B] [Field L] (φ : B →+* L)
    (f : Family B) (h : f ∈ VP B) : extend φ f ∈ VP L := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := ha n
  exact ⟨hv, by simpa only [extend, degree_map] using hd, mapRun φ hc⟩

theorem map_cube_eval {B L V : Type} [Field B] [Field L] (φ : B →+* L)
    {r : ℕ} (e : Fin r → Bool) (p : MvPolynomial (V ⊕ Fin r) B) :
    MvPolynomial.map φ
        (aeval (Sum.elim X fun i => if e i then 1 else 0) p : MvPolynomial V B) =
      aeval (Sum.elim X fun i => if e i then 1 else 0) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    cases v with
    | inl j => simp only [map_mul, hp] <;> simp
    | inr i => cases he : e i <;> simp only [map_mul, hp] <;> simp [he]

theorem vnp_extend {B L : Type} [Field B] [Field L] (φ : B →+* L)
    (f : Family B) (h : f ∈ VNP B) : extend φ f ∈ VNP L := by
  classical
  obtain ⟨r, g, hg, he⟩ := h
  refine ⟨r, fun n => MvPolynomial.map φ (g n), ?_, ?_⟩
  · exact vp_extend φ
      ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family B) hg
  · intro n
    change MvPolynomial.map φ (f.poly n) = _
    rw [he n, map_sum]
    exact Finset.sum_congr rfl fun e _ => map_cube_eval φ e (g n)

theorem strict_of_absolute_obstruction {B K L : Type}
    [Field B] [PerfectField B] [Field K] [Field L]
    [Algebra B K] [Algebra B L] [IsAlgClosed K]
    (f : Family B) (hvnp : f ∈ VNP B)
    (hard : extend (algebraMap B K) f ∉ VP K) : VP L ⊂ VNP L := by
  refine ⟨vp_subset_vnp L, ?_⟩
  intro hcollapse
  apply hard
  obtain ⟨a, ha⟩ := hcollapse (vnp_extend (algebraMap B L) f hvnp)
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := ha n
  refine ⟨hv, by simpa only [extend, degree_map] using hd, ?_⟩
  refine specializeRun (K := K) (L := L) ?_ (f.poly n) (n ^ a + a) hc
  intro E _ _ _
  first
  | exact ⟨IsSepClosed.lift⟩
  | exact ⟨IsAlgClosed.lift⟩
  | exact ⟨by exact?⟩
  | exact?

theorem P_of_primeField_obstructions
    (hzero : ∃ f : Family ℚ, f ∈ VNP ℚ ∧
      extend (algebraMap ℚ (AlgebraicClosure ℚ)) f ∉ VP (AlgebraicClosure ℚ))
    (hpos : ∀ (p : ℕ) [Fact p.Prime], ∃ f : Family (ZMod p), f ∈ VNP (ZMod p) ∧
      extend (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) f ∉
        VP (AlgebraicClosure (ZMod p))) : P := by
  intro L _
  obtain ⟨p, hp⟩ := CharP.exists L
  letI : CharP L p := hp
  rcases CharP.char_is_prime_or_zero L p with hprime | rfl
  · letI : Fact p.Prime := ⟨hprime⟩
    letI : Algebra (ZMod p) L := (ZMod.castHom (dvd_refl p) L).toAlgebra
    obtain ⟨f, hf, hh⟩ := hpos p
    exact strict_of_absolute_obstruction (L := L) f hf hh
  · letI : CharZero L := CharP.charP_to_charZero L
    obtain ⟨f, hf, hh⟩ := hzero
    exact strict_of_absolute_obstruction (L := L) f hf hh

end ScalarObstruction
```

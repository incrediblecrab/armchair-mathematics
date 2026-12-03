```lean
theorem computes_map_coeff {R S V : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) :
    Computes (map φ p) s := by
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  refine ⟨fun i => map φ (l i), ?_, o, ho, congrArg (map φ) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, h⟩ | ⟨c, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl ⟨v, by simp [h]⟩
  · exact Or.inr (Or.inl ⟨φ c, by simp [h]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [h]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [h]⟩))

theorem computes_lift_finite_adjoin (k : Type) {K V : Type} [Field k] [Field K]
    [Algebra k K] {p : MvPolynomial V K} {s : ℕ} (hp : Computes p s) :
    ∃ (T : Finset K) (q : MvPolynomial V (Algebra.adjoin k (T : Set K))),
      Computes q s ∧ map (Algebra.adjoin k (T : Set K)).val.toRingHom q = p := by
  classical
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  let c : ℕ → K := fun t => constantCoeff (l t)
  let T := (Finset.range s).image c
  let A := Algebra.adjoin k (T : Set K)
  let ι : A →+* K := A.val.toRingHom
  have hc (t : ℕ) (ht : t < s) : c t ∈ A :=
    Algebra.subset_adjoin (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩)
  have hc' (t : ℕ) (ht : t < s) (b : K) (h : l t = C b) : b ∈ A := by
    simpa [c, h] using hc t ht
  have lifts (t : ℕ) : ∃ q : MvPolynomial V A, t < s → map ι q = l t := by
    induction t using Nat.strong_induction_on
    rename_i t ih
    by_cases ht : t < s
    · rcases hl t ht with ⟨v, h⟩ | ⟨b, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · exact ⟨X v, fun _ => (map_X ι v).trans h.symm⟩
      · exact ⟨C ⟨b, hc' t ht b h⟩, fun _ => (map_C ι _).trans h.symm⟩
      · obtain ⟨u, hu⟩ := ih i hi
        obtain ⟨v, hv⟩ := ih j hj
        exact ⟨u + v, fun _ => by rw [map_add, hu (hi.trans ht), hv (hj.trans ht), h]⟩
      · obtain ⟨u, hu⟩ := ih i hi
        obtain ⟨v, hv⟩ := ih j hj
        exact ⟨u * v, fun _ => by rw [map_mul, hu (hi.trans ht), hv (hj.trans ht), h]⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose q hq using lifts
  have hinj := MvPolynomial.map_injective (σ := V) ι (fun x y h => Subtype.ext h)
  refine ⟨T, q o, ⟨q, ?_, o, ho, rfl⟩, (hq o ho).trans hout⟩
  intro t ht
  rcases hl t ht with ⟨v, h⟩ | ⟨b, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl ⟨v, hinj (by rw [hq t ht, map_X, h])⟩
  · refine Or.inr (Or.inl ⟨⟨b, hc' t ht b h⟩, hinj ?_⟩)
    rw [hq t ht, map_C, h]
    rfl
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, hinj (by
      rw [hq t ht, map_add, hq i (hi.trans ht), hq j (hj.trans ht), h])⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, hinj (by
      rw [hq t ht, map_mul, hq i (hi.trans ht), hq j (hj.trans ht), h])⟩))

theorem finite_adjoin_residue {k K : Type} [Field k] [Field K] [Algebra k K]
    (T : Finset K) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E), Module.Finite k E ∧
      Nonempty (Algebra.adjoin k (T : Set K) →ₐ[k] E) := by
  classical
  let A := Algebra.adjoin k (T : Set K)
  let _ : Algebra.FiniteType k A := A.fg_iff_finiteType.mp (Subalgebra.fg_adjoin_finset T)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let _ : M.IsMaximal := hM
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  let π := Ideal.Quotient.mkₐ k M
  let _ : Algebra.FiniteType k (A ⧸ M) :=
    Algebra.FiniteType.of_surjective π Ideal.Quotient.mk_surjective
  exact ⟨A ⧸ M, inferInstance, inferInstance,
    finite_of_finite_type_of_isJacobsonRing k (A ⧸ M), ⟨π⟩⟩

theorem finite_adjoin_specializes {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [IsAlgClosed L] (T : Finset K) :
    Nonempty (Algebra.adjoin k (T : Set K) →ₐ[k] L) := by
  obtain ⟨E, _, _, hE, ⟨π⟩⟩ := finite_adjoin_residue (k := k) T
  let _ : Module.Finite k E := hE
  exact ⟨(IsAlgClosed.lift : E →ₐ[k] L).comp π⟩

theorem map_algHom_base {k A L V : Type} [CommSemiring k] [CommSemiring A] [CommSemiring L]
    [Algebra k A] [Algebra k L] (φ : A →ₐ[k] L) (p : MvPolynomial V k) :
    map φ.toRingHom (map (algebraMap k A) p) = map (algebraMap k L) p := by
  have he : φ.toRingHom.comp (algebraMap k A) = algebraMap k L :=
    RingHom.ext fun x => φ.commutes x
  rw [map_map, he]

theorem computes_over_finite_adjoin {k K V : Type} [Field k] [Field K] [Algebra k K]
    (p : MvPolynomial V k) {s : ℕ} (hp : Computes (map (algebraMap k K) p) s) :
    ∃ T : Finset K, Computes (map (algebraMap k (Algebra.adjoin k (T : Set K))) p) s := by
  obtain ⟨T, q, hq, he⟩ := computes_lift_finite_adjoin k hp
  let A := Algebra.adjoin k (T : Set K)
  have hqp : q = map (algebraMap k A) p := by
    apply MvPolynomial.map_injective A.val.toRingHom (fun _ _ h => Subtype.ext h)
    exact he.trans (map_algHom_base A.val p).symm
  exact ⟨T, hqp ▸ hq⟩

theorem computes_over_finite_extension {k K V : Type} [Field k] [Field K] [Algebra k K]
    (p : MvPolynomial V k) {s : ℕ} (hp : Computes (map (algebraMap k K) p) s) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E), Module.Finite k E ∧
      Computes (map (algebraMap k E) p) s := by
  obtain ⟨T, hT⟩ := computes_over_finite_adjoin p hp
  obtain ⟨E, iE, aE, hE, ⟨φ⟩⟩ := finite_adjoin_residue (k := k) T
  exact ⟨E, iE, aE, hE, (map_algHom_base φ p) ▸ computes_map_coeff φ.toRingHom hT⟩

theorem computes_specialize_algClosed {k K L V : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [IsAlgClosed L] (p : MvPolynomial V k) {s : ℕ}
    (hp : Computes (map (algebraMap k K) p) s) :
    Computes (map (algebraMap k L) p) s := by
  obtain ⟨T, hT⟩ := computes_over_finite_adjoin p hp
  obtain ⟨φ⟩ := finite_adjoin_specializes (k := k) (L := L) T
  exact (map_algHom_base φ p) ▸ computes_map_coeff φ.toRingHom hT

theorem computes_over_algebraicClosure {k K V : Type} [Field k] [Field K] [Algebra k K]
    (p : MvPolynomial V k) {s : ℕ} (hp : Computes (map (algebraMap k K) p) s) :
    Computes (map (algebraMap k (AlgebraicClosure k)) p) s :=
  computes_specialize_algClosed p hp

noncomputable def familyBaseChange {k : Type} (L : Type) [Field k] [Field L]
    [Algebra k L] (f : Family k) : Family L where
  vars := f.vars
  fin := f.fin
  poly n := map (algebraMap k L) (f.poly n)

theorem totalDegree_map_injCoeff {R S V : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (hi : Function.Injective φ) (p : MvPolynomial V R) :
    (map φ p).totalDegree = p.totalDegree := by
  classical
  have hs : (map φ p).support = p.support := by
    ext d
    rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, coeff_map]
    exact not_congr ⟨fun h => hi (h.trans (map_zero φ).symm), fun h => h ▸ map_zero φ⟩
  unfold MvPolynomial.totalDegree
  rw [hs]

theorem totalDegree_map_coeff_le {R S V : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (q : MvPolynomial V R) : (map φ q).totalDegree ≤ q.totalDegree := by
  classical
  have hs : (map φ q).support ⊆ q.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, coeff_map] at hd
    rw [MvPolynomial.mem_support_iff]
    intro h
    exact hd (h ▸ map_zero φ)
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono hs

theorem vp_specialize_algClosed {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [IsAlgClosed L] (f : Family k)
    (hf : familyBaseChange K f ∈ VP K) : familyBaseChange L f ∈ VP L := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := ha n
  change (map (algebraMap k K) (f.poly n)).totalDegree ≤ _ at hd
  refine ⟨hv, ?_, computes_specialize_algClosed (K := K) (f.poly n) hc⟩
  change (map (algebraMap k L) (f.poly n)).totalDegree ≤ _
  rwa [totalDegree_map_injCoeff _ (algebraMap k L).injective,
    ← totalDegree_map_injCoeff _ (algebraMap k K).injective]

theorem vp_familyBaseChange {k K : Type} [Field k] [Field K] [Algebra k K]
    {f : Family k} (hf : f ∈ VP k) : familyBaseChange K f ∈ VP K := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := ha n
  refine ⟨hv, ?_, computes_map_coeff (algebraMap k K) hc⟩
  change (map (algebraMap k K) (f.poly n)).totalDegree ≤ _
  rwa [totalDegree_map_injCoeff _ (algebraMap k K).injective]

theorem bitEval_map_coeff {R S V : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {r : ℕ} (e : Fin r → Bool) (q : MvPolynomial (V ⊕ Fin r) R) :
    map φ (aeval (Sum.elim (X : V → MvPolynomial V R) fun i => if e i then 1 else 0) q) =
      aeval (Sum.elim (X : V → MvPolynomial V S) fun i => if e i then 1 else 0) (map φ q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp, map_X, aeval_X]
    cases v with
    | inl v => simp
    | inr i => cases h : e i <;> simp [h]

noncomputable def bitSum {R V : Type} [CommSemiring R] {r : ℕ}
    (q : MvPolynomial (V ⊕ Fin r) R) : MvPolynomial V R :=
  ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) q

theorem bitSum_map {R S V : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {r : ℕ} (q : MvPolynomial (V ⊕ Fin r) R) :
    map φ (bitSum q) = bitSum (map φ q) := by
  unfold bitSum
  rw [map_sum]
  exact Finset.sum_congr rfl fun e _ => bitEval_map_coeff φ e q

theorem vnp_familyBaseChange {k K : Type} [Field k] [Field K] [Algebra k K]
    {f : Family k} (hf : f ∈ VNP k) : familyBaseChange K f ∈ VNP K := by
  obtain ⟨r, g, hg, he⟩ := hf
  let G : Family k := { vars := fun n => f.vars n ⊕ Fin (r n), poly := g }
  refine ⟨r, fun n => map (algebraMap k K) (g n), vp_familyBaseChange (f := G) hg, ?_⟩
  intro n
  exact (congrArg (map (algebraMap k K)) (he n)).trans (bitSum_map _ (g n))

theorem specialize_verifier_algClosed {k K L V : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [IsAlgClosed L] (p : MvPolynomial V k) {s r : ℕ}
    {g : MvPolynomial (V ⊕ Fin r) K} (hc : Computes g s)
    (hg : map (algebraMap k K) p = bitSum g) :
    ∃ g' : MvPolynomial (V ⊕ Fin r) L, Computes g' s ∧ g'.totalDegree ≤ g.totalDegree ∧
      map (algebraMap k L) p = bitSum g' := by
  obtain ⟨T, q, hq, he⟩ := computes_lift_finite_adjoin k hc
  let A := Algebra.adjoin k (T : Set K)
  have hinj : Function.Injective A.val.toRingHom := fun _ _ h => Subtype.ext h
  have heq : map (algebraMap k A) p = bitSum q := by
    apply MvPolynomial.map_injective A.val.toRingHom hinj
    exact (map_algHom_base A.val p).trans
      (hg.trans ((bitSum_map A.val.toRingHom q).trans (congrArg bitSum he)).symm)
  obtain ⟨φ⟩ := finite_adjoin_specializes (k := k) (L := L) T
  refine ⟨map φ.toRingHom q, computes_map_coeff φ.toRingHom hq, ?_, ?_⟩
  · calc
      _ ≤ q.totalDegree := totalDegree_map_coeff_le _ q
      _ = (map A.val.toRingHom q).totalDegree := (totalDegree_map_injCoeff _ hinj q).symm
      _ = _ := congrArg MvPolynomial.totalDegree he
  · exact (map_algHom_base φ p).symm.trans
      ((congrArg (map φ.toRingHom) heq).trans (bitSum_map φ.toRingHom q))

theorem vnp_specialize_algClosed {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [IsAlgClosed L] (f : Family k)
    (hf : familyBaseChange K f ∈ VNP K) : familyBaseChange L f ∈ VNP L := by
  obtain ⟨r, g, ⟨a, ha⟩, he⟩ := hf
  have H (n : ℕ) := specialize_verifier_algClosed (K := K) (L := L) (f.poly n)
    (g := g n) (ha n).2.2 (he n)
  choose q hq hd heq using H
  exact ⟨r, q, ⟨a, fun n => ⟨(ha n).1, (hd n).trans (ha n).2.1, hq n⟩⟩, heq⟩

theorem strict_over_extension_of_hard_over_closure {k K : Type}
    [Field k] [Field K] [Algebra k K] (f : Family k) (hf : f ∈ VNP k)
    (hard : familyBaseChange (AlgebraicClosure k) f ∉ VP (AlgebraicClosure k)) :
    VP K ⊂ VNP K := by
  refine ⟨vp_subset_vnp K, fun h => hard ?_⟩
  exact vp_specialize_algClosed (K := K) f (h (vnp_familyBaseChange hf))

def PrimeFieldWitness (k : Type) [Field k] : Prop :=
  ∃ f : Family k, f ∈ VNP k ∧ familyBaseChange (AlgebraicClosure k) f ∉ VP (AlgebraicClosure k)

theorem P_of_prime_field_witnesses (h₀ : PrimeFieldWitness ℚ)
    (hpos : ∀ (p : ℕ) [Fact p.Prime], PrimeFieldWitness (ZMod p)) : P := by
  intro K _
  obtain ⟨p, hp⟩ := CharP.exists K
  let _ : CharP K p := hp
  rcases CharP.char_is_prime_or_zero K p with hprime | rfl
  · let _ : Fact p.Prime := ⟨hprime⟩
    let _ : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
    obtain ⟨f, hf, hh⟩ := hpos p
    exact strict_over_extension_of_hard_over_closure f hf hh
  · let _ : CharZero K := (CharP.charP_zero_iff_charZero K).mp hp
    obtain ⟨f, hf, hh⟩ := h₀
    exact strict_over_extension_of_hard_over_closure f hf hh

#check computes_over_algebraicClosure
#check computes_over_finite_extension
#check vp_specialize_algClosed
#check vnp_specialize_algClosed
#check P_of_prime_field_witnesses
```

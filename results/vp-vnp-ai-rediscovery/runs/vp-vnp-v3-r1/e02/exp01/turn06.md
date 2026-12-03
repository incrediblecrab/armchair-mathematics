```lean
theorem computes_map_coeff {R S V : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) :
    Computes (map φ p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => map φ (l i), ?_, k, hk, congrArg (map φ) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, h⟩ | ⟨c, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl ⟨v, by simp [h]⟩
  · exact Or.inr (Or.inl ⟨φ c, by simp [h]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [h]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [h]⟩))

theorem computes_over_finite_adjoin {k K V : Type} [Field k] [Field K] [Algebra k K]
    (p : MvPolynomial V k) {s : ℕ} (hp : Computes (map (algebraMap k K) p) s) :
    ∃ T : Finset K, Computes (map (algebraMap k (Algebra.adjoin k (T : Set K))) p) s := by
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
    induction t using Nat.strong_induction_on with
    | h t ih =>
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
  refine ⟨T, q, ?_, o, ho, hinj ?_⟩
  · intro t ht
    rcases hl t ht with ⟨v, h⟩ | ⟨b, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
    · exact Or.inl ⟨v, hinj (by rw [hq t ht, map_X, h])⟩
    · refine Or.inr (Or.inl ⟨⟨b, hc' t ht b h⟩, hinj ?_⟩)
      rw [hq t ht, map_C, h]
      rfl
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, hinj (by
        rw [hq t ht, map_add, hq i (hi.trans ht), hq j (hj.trans ht), h])⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, hinj (by
        rw [hq t ht, map_mul, hq i (hi.trans ht), hq j (hj.trans ht), h])⟩))
  · rw [hq o ho, hout, map_map]
    rfl

theorem finiteType_field_specializes {k E L : Type} [Field k] [Field E] [Field L]
    [Algebra k E] [Algebra k L] [IsAlgClosed L] [Algebra.FiniteType k E] :
    Nonempty (E →ₐ[k] L) := by
  let _ : Module.Finite k E := finite_of_finite_type_of_isJacobsonRing k E
  exact ⟨IsAlgClosed.lift⟩

theorem finite_adjoin_specializes {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [IsAlgClosed L] (T : Finset K) :
    Nonempty (Algebra.adjoin k (T : Set K) →ₐ[k] L) := by
  classical
  let A := Algebra.adjoin k (T : Set K)
  let _ : Algebra.FiniteType k A := A.fg_iff_finiteType.mp (Subalgebra.fg_adjoin_finset T)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let _ : M.IsMaximal := hM
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  let π := Ideal.Quotient.mkₐ k M
  let _ : Algebra.FiniteType k (A ⧸ M) :=
    Algebra.FiniteType.of_surjective π Ideal.Quotient.mk_surjective
  obtain ⟨ψ⟩ := finiteType_field_specializes (k := k) (E := A ⧸ M) (L := L)
  exact ⟨ψ.comp π⟩

theorem computes_specialize_algClosed {k K L V : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [IsAlgClosed L] (p : MvPolynomial V k) {s : ℕ}
    (hp : Computes (map (algebraMap k K) p) s) :
    Computes (map (algebraMap k L) p) s := by
  obtain ⟨T, hT⟩ := computes_over_finite_adjoin p hp
  obtain ⟨φ⟩ := finite_adjoin_specializes (k := k) (L := L) T
  have he : φ.toRingHom.comp (algebraMap k (Algebra.adjoin k (T : Set K))) =
      algebraMap k L := RingHom.ext fun x => φ.commutes x
  simpa only [MvPolynomial.map_map, he] using computes_map_coeff φ.toRingHom hT

theorem computes_over_algebraicClosure {k K V : Type} [Field k] [Field K] [Algebra k K]
    (p : MvPolynomial V k) {s : ℕ} (hp : Computes (map (algebraMap k K) p) s) :
    Computes (map (algebraMap k (AlgebraicClosure k)) p) s :=
  computes_specialize_algClosed p hp

noncomputable def familyBaseChange {k : Type} (L : Type) [Field k] [Field L]
    [Algebra k L] (f : Family k) : Family L where
  vars := f.vars
  fin := f.fin
  poly n := map (algebraMap k L) (f.poly n)

theorem totalDegree_fieldMap {k K V : Type} [Field k] [Field K] (φ : k →+* K)
    (p : MvPolynomial V k) : (map φ p).totalDegree = p.totalDegree := by
  classical
  have hs : (map φ p).support = p.support := by
    ext d
    rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, coeff_map]
    exact not_congr ⟨fun h => φ.injective (h.trans (map_zero φ).symm),
      fun h => h ▸ map_zero φ⟩
  unfold MvPolynomial.totalDegree
  rw [hs]

theorem vp_specialize_algClosed {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [IsAlgClosed L] (f : Family k)
    (hf : familyBaseChange K f ∈ VP K) : familyBaseChange L f ∈ VP L := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := ha n
  change (map (algebraMap k K) (f.poly n)).totalDegree ≤ _ at hd
  refine ⟨hv, ?_, computes_specialize_algClosed (K := K) (f.poly n) hc⟩
  change (map (algebraMap k L) (f.poly n)).totalDegree ≤ _
  simpa only [totalDegree_fieldMap] using hd

theorem vp_familyBaseChange {k K : Type} [Field k] [Field K] [Algebra k K]
    {f : Family k} (hf : f ∈ VP k) : familyBaseChange K f ∈ VP K := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := ha n
  refine ⟨hv, ?_, computes_map_coeff (algebraMap k K) hc⟩
  change (map (algebraMap k K) (f.poly n)).totalDegree ≤ _
  rwa [totalDegree_fieldMap]

theorem bitEval_map_coeff {k K V : Type} [Field k] [Field K] (φ : k →+* K)
    {r : ℕ} (e : Fin r → Bool) (q : MvPolynomial (V ⊕ Fin r) k) :
    map φ (aeval (Sum.elim (X : V → MvPolynomial V k) fun i => if e i then 1 else 0) q) =
      aeval (Sum.elim (X : V → MvPolynomial V K) fun i => if e i then 1 else 0) (map φ q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    cases v with
    | inl v => simp [hp]
    | inr i => cases h : e i <;> simp [h, hp]

theorem vnp_familyBaseChange {k K : Type} [Field k] [Field K] [Algebra k K]
    {f : Family k} (hf : f ∈ VNP k) : familyBaseChange K f ∈ VNP K := by
  obtain ⟨r, g, hg, he⟩ := hf
  let G : Family k := { vars := fun n => f.vars n ⊕ Fin (r n), poly := g }
  refine ⟨r, fun n => map (algebraMap k K) (g n), vp_familyBaseChange (f := G) hg, ?_⟩
  intro n
  change map (algebraMap k K) (f.poly n) = _
  rw [he n, map_sum]
  exact Finset.sum_congr rfl fun e _ => bitEval_map_coeff _ e _

theorem strict_over_extension_of_hard_over_closure {k K : Type}
    [Field k] [Field K] [Algebra k K] (f : Family k) (hf : f ∈ VNP k)
    (hard : familyBaseChange (AlgebraicClosure k) f ∉ VP (AlgebraicClosure k)) :
    VP K ⊂ VNP K := by
  refine ⟨vp_subset_vnp K, fun h => hard ?_⟩
  exact vp_specialize_algClosed (K := K) f (h (vnp_familyBaseChange hf))
```

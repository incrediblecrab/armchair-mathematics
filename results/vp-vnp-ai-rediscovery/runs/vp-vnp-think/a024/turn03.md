```lean
namespace ClosedTransfer

noncomputable def changeField {K L : Type} [Field K] [Field L]
    (φ : K →+* L) (f : Family K) : Family L where
  vars := f.vars
  fin := f.fin
  poly n := MvPolynomial.map φ (f.poly n)

private theorem mapTape {K L V : Type} [Field K] [Field L] (φ : K →+* L)
    {p : MvPolynomial V K} {s : ℕ} (h : Computes p s) :
    Computes (MvPolynomial.map φ p) s := by
  obtain ⟨l, hl, k, hk, ho⟩ := h
  let μ : MvPolynomial V K →+* MvPolynomial V L := MvPolynomial.map φ
  refine ⟨fun i => μ (l i), ?_, k, hk, congrArg μ ho⟩
  intro t ht
  rcases hl t ht with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl ⟨v, by simp [μ, h]⟩
  · exact Or.inr (Or.inl ⟨φ a, by simp [μ, h]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, (congrArg μ h).trans (map_add μ _ _)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, (congrArg μ h).trans (map_mul μ _ _)⟩))

private theorem mapDegree {K L V : Type} [Field K] [Field L]
    (φ : K →+* L) (p : MvPolynomial V K) :
    (MvPolynomial.map φ p).totalDegree = p.totalDegree := by
  classical
  have hz (a : K) : φ a = 0 ↔ a = 0 := by
    constructor
    · intro h
      exact φ.injective (h.trans (map_zero φ).symm)
    · rintro rfl
      exact map_zero φ
  first
  | apply MvPolynomial.totalDegree_map_eq_of_injective <;> exact φ.injective
  | apply MvPolynomial.totalDegree_map_eq <;> exact φ.injective
  | have hs : (MvPolynomial.map φ p).support = p.support := by
      first
      | apply MvPolynomial.support_map_of_injective <;> exact φ.injective
      | apply MvPolynomial.support_map <;> exact φ.injective
      | ext d
        first
        | simpa [MvPolynomial.mem_support_iff, hz]
        | simpa [Finsupp.mem_support_iff, hz]
        | change d ∈ (MvPolynomial.map φ p).coeff.support ↔ d ∈ p.coeff.support
          simpa only [Finsupp.mem_support_iff, MvPolynomial.coeff_map, hz]
      | exact?
    simp [MvPolynomial.totalDegree, hs]
  | exact?

private theorem mapVP {K L : Type} [Field K] [Field L] (φ : K →+* L)
    {f : Family K} (h : f ∈ VP K) : changeField φ f ∈ VP L := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, ht⟩ := ha n
  exact ⟨hv, (mapDegree φ _).le.trans hd, mapTape φ ht⟩

private theorem mapBits {K L V : Type} [Field K] [Field L] (φ : K →+* L)
    {r : ℕ} (e : Fin r → Bool) (q : MvPolynomial (V ⊕ Fin r) K) :
    MvPolynomial.map φ
      (aeval (Sum.elim (X : V → MvPolynomial V K) fun i => if e i then 1 else 0) q) =
      aeval (Sum.elim (X : V → MvPolynomial V L) fun i => if e i then 1 else 0)
        (MvPolynomial.map φ q) := by
  induction q using MvPolynomial.induction_on
  · simp
  · simp_all only [map_add]
  · rename_i p v ih
    cases v with
    | inl i => simp [ih]
    | inr i => cases he : e i <;> simp [he, ih]

theorem mapVNP {K L : Type} [Field K] [Field L] (φ : K →+* L)
    {f : Family K} (h : f ∈ VNP K) : changeField φ f ∈ VNP L := by
  classical
  obtain ⟨r, g, hg, he⟩ := h
  refine ⟨r, fun n => MvPolynomial.map φ (g n), mapVP φ hg, ?_⟩
  intro n
  change MvPolynomial.map φ (f.poly n) = _
  rw [he n, map_sum]
  exact Finset.sum_congr rfl fun e _ => mapBits φ e (g n)

set_option maxHeartbeats 2000000 in
private theorem descendTape {K L V : Type} [Field K] [IsAlgClosed K]
    [CommRing L] [Nontrivial L] [Algebra K L] {p : MvPolynomial V K} {s : ℕ}
    (hs : Computes (MvPolynomial.map (algebraMap K L) p) s) : Computes p s := by
  classical
  obtain ⟨l, hl, k, hk, hout⟩ := hs
  let c (i : Fin s) : L := constantCoeff (l i.val)
  let A : Subalgebra K L := Algebra.adjoin K (Set.range c)
  have hfg : A.FG := by
    refine ⟨Finset.univ.image c, ?_⟩
    simp [A]
  letI : Algebra.FiniteType K A := (Subalgebra.fg_iff_finiteType A).mp hfg
  have hpoint : Nonempty (A →ₐ[K] K) := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal A
    letI : M.IsMaximal := hM
    letI : Field (A ⧸ M) := Ideal.Quotient.field M
    letI : Algebra.FiniteType K (A ⧸ M) := inferInstance
    have hfield : IsField (A ⧸ M) := Field.toIsField _
    letI : Module.Finite K (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ M)
    let ρ : (A ⧸ M) →ₐ[K] K := IsSepClosed.lift
    exact ⟨ρ.comp (Ideal.Quotient.mkₐ K M)⟩
  obtain ⟨φ⟩ := hpoint
  let ι : A →+* L := A.val.toRingHom
  let μ : MvPolynomial V A →+* MvPolynomial V L := MvPolynomial.map ι
  have hμ : Function.Injective μ := by
    apply MvPolynomial.map_injective
    exact fun _ _ h => Subtype.ext h
  have leaf (t : ℕ) (ht : t < s) (a : L) (ha : l t = C a) : a ∈ A := by
    have h : c ⟨t, ht⟩ ∈ A :=
      Algebra.subset_adjoin (show c ⟨t, ht⟩ ∈ Set.range c from ⟨_, rfl⟩)
    simpa [c, ha] using h
  have liftGate : ∀ t, t < s → ∃ q : MvPolynomial V A, μ q = l t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      rcases hl t ht with ⟨v, hv⟩ | ⟨a, ha⟩ |
        ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
      · exact ⟨X v, by simp [μ, hv]⟩
      · exact ⟨C (⟨a, leaf t ht a ha⟩ : A), by simp [μ, ι, ha]⟩
      · obtain ⟨u, hu⟩ := ih i hi (hi.trans ht)
        obtain ⟨v, hv⟩ := ih j hj (hj.trans ht)
        exact ⟨u + v, (map_add μ u v).trans (by rw [hu, hv, hadd])⟩
      · obtain ⟨u, hu⟩ := ih i hi (hi.trans ht)
        obtain ⟨v, hv⟩ := ih j hj (hj.trans ht)
        exact ⟨u * v, (map_mul μ u v).trans (by rw [hu, hv, hmul])⟩
  let u (t : ℕ) : MvPolynomial V A :=
    if ht : t < s then (liftGate t ht).choose else 0
  have hu (t : ℕ) (ht : t < s) : μ (u t) = l t := by
    simpa only [u, dif_pos ht] using (liftGate t ht).choose_spec
  let π : MvPolynomial V A →+* MvPolynomial V K := MvPolynomial.map φ.toRingHom
  refine ⟨fun t => π (u t), ?_, k, hk, ?_⟩
  · intro t ht
    rcases hl t ht with ⟨v, hv⟩ | ⟨a, ha⟩ |
      ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
    · have h : u t = X v := hμ (by simpa [μ] using (hu t ht).trans hv)
      exact Or.inl ⟨v, by simp [π, h]⟩
    · let b : A := ⟨a, leaf t ht a ha⟩
      have h : u t = C b := hμ (by simpa [μ, ι, b] using (hu t ht).trans ha)
      exact Or.inr (Or.inl ⟨φ b, by simp [π, h]⟩)
    · have h : u t = u i + u j := hμ (by
        rw [hu t ht, map_add, hu i (hi.trans ht), hu j (hj.trans ht), hadd])
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, (congrArg π h).trans (map_add π _ _)⟩))
    · have h : u t = u i * u j := hμ (by
        rw [hu t ht, map_mul, hu i (hi.trans ht), hu j (hj.trans ht), hmul])
      exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, (congrArg π h).trans (map_mul π _ _)⟩))
  · have hι : ι.comp (algebraMap K A) = algebraMap K L := RingHom.ext fun _ => rfl
    have hp : u k = MvPolynomial.map (algebraMap K A) p := by
      apply hμ
      rw [hu k hk, hout]
      simp [μ, MvPolynomial.map_map, hι]
    have hφ : φ.toRingHom.comp (algebraMap K A) = RingHom.id K :=
      RingHom.ext fun a => by simp
    have hid (q : MvPolynomial V K) : MvPolynomial.map (RingHom.id K) q = q := by
      induction q using MvPolynomial.induction_on <;> simp_all
    simpa [π, hp, MvPolynomial.map_map, hφ] using hid p

set_option maxHeartbeats 2000000 in
theorem separation_of_geometric_witness {k F : Type} [Field k] [PerfectField k]
    [Field F] [Algebra k F] {f : Family k} (hvnp : f ∈ VNP k)
    (hhard : changeField (algebraMap k (AlgebraicClosure k)) f ∉ VP (AlgebraicClosure k)) :
    VP F ⊂ VNP F := by
  classical
  let β := algebraMap F (AlgebraicClosure F)
  letI : Algebra k (AlgebraicClosure F) := (β.comp (algebraMap k F)).toAlgebra
  let j : AlgebraicClosure k →ₐ[k] AlgebraicClosure F := by
    first | exact IsSepClosed.lift | exact?
  letI : Algebra (AlgebraicClosure k) (AlgebraicClosure F) := j.toRingHom.toAlgebra
  have square :
      (algebraMap (AlgebraicClosure k) (AlgebraicClosure F)).comp
        (algebraMap k (AlgebraicClosure k)) = β.comp (algebraMap k F) :=
    RingHom.ext fun a => j.commutes a
  refine ⟨vp_subset_vnp F, ?_⟩
  intro hcollapse
  obtain ⟨a, ha⟩ := hcollapse (mapVNP (algebraMap k F) hvnp)
  apply hhard
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, ht⟩ := ha n
  change (MvPolynomial.map (algebraMap k F) (f.poly n)).totalDegree ≤ _ at hd
  change Computes (MvPolynomial.map (algebraMap k F) (f.poly n)) _ at ht
  refine ⟨hv, ?_, ?_⟩
  · change (MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (f.poly n)).totalDegree ≤ _
    rw [mapDegree]
    rwa [mapDegree] at hd
  · apply descendTape (L := AlgebraicClosure F)
    change Computes (MvPolynomial.map (algebraMap (AlgebraicClosure k) (AlgebraicClosure F))
      (MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (f.poly n))) _
    simpa only [MvPolynomial.map_map, square] using mapTape β ht

set_option maxHeartbeats 2000000 in
theorem P_of_geometric_prime_witnesses
    (h₀ : ∃ f ∈ VNP ℚ,
      changeField (algebraMap ℚ (AlgebraicClosure ℚ)) f ∉ VP (AlgebraicClosure ℚ))
    (hpos : ∀ (p : ℕ) [Fact p.Prime], ∃ f ∈ VNP (ZMod p),
      changeField (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) f ∉
        VP (AlgebraicClosure (ZMod p))) : P := by
  intro F instF
  obtain ⟨p, hp⟩ : ∃ p : ℕ, CharP F p := ⟨ringChar F, inferInstance⟩
  letI : CharP F p := hp
  rcases CharP.char_is_prime_or_zero F p with hprime | rfl
  · letI : Fact p.Prime := ⟨hprime⟩
    letI : Algebra (ZMod p) F := by
      first | infer_instance | exact (ZMod.castHom (dvd_refl p) F).toAlgebra
    obtain ⟨f, hv, hh⟩ := hpos p
    exact separation_of_geometric_witness (F := F) hv hh
  · letI : CharZero F := by
      first | exact CharP.charP_to_charZero F | exact?
    obtain ⟨f, hv, hh⟩ := h₀
    exact separation_of_geometric_witness (F := F) hv hh

end ClosedTransfer
```

```lean
namespace TorusDescent
open MvPolynomial
open scoped BigOperators

theorem finite_field_of_finiteType_int (K : Type) [Field K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  have hf : (algebraMap ℤ K).Finite := by
    apply RingHom.finite_of_algHom_finiteType_of_isJacobsonRing (algebraMap ℤ K) (RingHom.id K)
    simpa using RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℤ K)
  haveI : Module.Finite ℤ K := by
    first | exact RingHom.finite_algebraMap.mp hf | exact hf | exact?
  have hi : (algebraMap ℤ K).IsIntegral := by
    first | exact hf.isIntegral | exact fun x => Algebra.IsIntegral.isIntegral x | exact?
  have hm := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap ℤ K) hi (⊥ : Ideal K)
  have hk : ∃ a : ℤ, a ≠ 0 ∧ algebraMap ℤ K a = 0 := by
    by_contra hn
    have he : Ideal.comap (algebraMap ℤ K) (⊥ : Ideal K) = ⊥ := by
      refine le_antisymm (fun a ha => ?_) bot_le
      change a = 0
      by_contra han
      exact hn ⟨a, han, ha⟩
    rw [he] at hm
    have h2 : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.subset_span (by simp)
    have hl : (⊥ : Ideal ℤ) < Ideal.span {(2 : ℤ)} := lt_of_le_of_ne bot_le (by
      intro hh
      rw [← hh] at h2
      change (2 : ℤ) = 0 at h2
      norm_num at h2)
    have ht : Ideal.span {(2 : ℤ)} = ⊤ := by
      first | exact hm.1.2 _ hl | exact hm.1.2 hl | exact hm.out.2 _ hl | exact hm.out.2 hl
    have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := by simp [ht]
    have hd : (2 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp h1
    norm_num at hd
  obtain ⟨a, ha, haz⟩ := hk
  apply Module.finite_of_fg_torsion
  intro x
  have hreg : a ∈ nonZeroDivisors ℤ := by
    first | exact mem_nonZeroDivisors_iff_ne_zero.mpr ha | simpa using ha
  have hx : a • x = 0 := by
    simp only [zsmul_eq_mul, show (a : K) = 0 from haz, zero_mul]
  first | exact ⟨⟨a, hreg⟩, hx⟩ | exact ⟨a, hreg, hx⟩ | exact ⟨a, ha, hx⟩

theorem finite_residue (B : Type) [CommRing B] [Nontrivial B] [Algebra.FiniteType ℤ B] :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Nonempty (B →+* K) := by
  classical
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  letI := hm
  letI := Ideal.Quotient.field m
  haveI : Algebra.FiniteType ℤ (B ⧸ m) := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  haveI : Finite (B ⧸ m) := finite_field_of_finiteType_int _
  exact ⟨B ⧸ m, inferInstance, Fintype.ofFinite _, ⟨Ideal.Quotient.mk m⟩⟩

theorem map_subst {R S α β : Type} [CommRing R] [CommRing S] (h : R →+* S)
    (u : α → MvPolynomial β R) (p : MvPolynomial α R) :
    map h (aeval u p) = aeval (fun i => map h (u i)) (map h p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, map_X, aeval_X, hp]

theorem eval_subst {K α β : Type} [Field K] (x : β → K)
    (u : α → MvPolynomial β K) (p : MvPolynomial α K) :
    eval x (aeval u p) = eval (fun i => eval x (u i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, eval_X, hp]

noncomputable def liftPoly {α R : Type} [CommRing R] (p : MvPolynomial α R) :
    MvPolynomial (Option α) R := aeval (fun i => X (some i)) p

theorem slice_swap {α A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial α ℂ) :
    ∃ u : Option α → MvPolynomial (Option α) ℂ,
      u none = liftPoly (e Polynomial.X) ∧ ∀ i, aeval u (u i) = X i := by
  let R := MvPolynomial (Option α) ℂ
  let inc : MvPolynomial α ℂ →ₐ[ℂ] R := aeval (fun i => X (some i))
  let c : A →ₐ[ℂ] R := (inc.comp e.toAlgHom).comp Polynomial.CAlgHom
  let T : Polynomial A →ₐ[ℂ] R :=
    Polynomial.eval₂AlgHom c (X none) (fun _ => Commute.all _ _)
  let h := T.comp e.symm.toAlgHom
  let u : Option α → R
    | none => inc (e Polynomial.X)
    | some i => h (X i)
  let U : R →ₐ[ℂ] R := aeval u
  have incX (i : α) : inc (X i) = X (some i) := aeval_X _ _
  have UX (i : Option α) : U (X i) = u i := aeval_X _ _
  have TX : T Polynomial.X = X none := by simp [T, Polynomial.eval₂AlgHom_apply]
  have TC (a : A) : T (Polynomial.C a) = inc (e (Polynomial.C a)) := by
    change T (Polynomial.C a) = c a
    simp [T, Polynomial.eval₂AlgHom_apply]
  have hE (p : Polynomial A) : h (e p) = T p := by
    change T (e.symm (e p)) = T p
    rw [e.symm_apply_apply]
  have UI : U.comp inc = h := by
    apply MvPolynomial.algHom_ext
    intro i
    change U (inc (X i)) = h (X i)
    rw [incX, UX]
  have ui (p : MvPolynomial α ℂ) : U (inc p) = h p := DFunLike.congr_fun UI p
  have UT : U.comp T = inc.comp e.toAlgHom := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro a
      change U (T (Polynomial.C a)) = inc (e (Polynomial.C a))
      rw [TC, ui, hE, TC]
    · change U (T Polynomial.X) = inc (e Polynomial.X)
      rw [TX, UX]
  refine ⟨u, rfl, ?_⟩
  intro i
  cases i with
  | none =>
    change U (inc (e Polynomial.X)) = X none
    rw [ui, hE, TX]
  | some j =>
    change U (T (e.symm (X j))) = X (some j)
    have ut (p : Polynomial A) : U (T p) = inc (e p) := DFunLike.congr_fun UT p
    rw [ut, e.apply_symm_apply, incX]

theorem swap_count {X K : Type} [Fintype X] [Field K] [Fintype K] [DecidableEq K]
    (s : X → K) (e : X × K ≃ X × K) (he : ∀ p, s (e p).1 = p.2) :
    Fintype.card X = Fintype.card {x // s x = 0} * Fintype.card K := by
  let S := {x // s x = 0}
  let u (z : S × K) : X × K := (z.1.1, z.2)
  have hz (z : S × K) : (e.symm (u z)).2 = 0 := by
    rw [← he, e.apply_symm_apply]
    exact z.1.2
  let d : X ≃ S × K :=
    { toFun := fun x => (⟨(e (x,0)).1, he (x,0)⟩, (e (x,0)).2)
      invFun := fun z => (e.symm (u z)).1
      left_inv := fun x => by
        change (e.symm (e (x,0))).1 = x
        rw [e.symm_apply_apply]
      right_inv := fun z => by
        have hpair : ((e.symm (u z)).1, (0 : K)) = e.symm (u z) :=
          Prod.ext rfl (hz z).symm
        have hh := (congrArg e hpair).trans (e.apply_symm_apply (u z))
        apply Prod.ext
        · exact Subtype.ext (congrArg (fun p : X × K => p.1) hh)
        · exact congrArg (fun p : X × K => p.2) hh }
  simpa only [Fintype.card_prod] using Fintype.card_congr d

abbrev Base (ι K : Type) := (ι → K) × K
abbrev V (ι : Type) := Option (Option (Option ι))

def extendPt {α K : Type} (x : α → K) (z : K) : Option α → K
  | none => z
  | some i => x i

private def pack {ι K : Type} : (Base ι K × K) × K ≃ (V ι → K) where
  toFun p := extendPt (extendPt (extendPt p.1.1.1 p.1.1.2) p.1.2) p.2
  invFun x := (((fun i => x (some (some (some i))), x (some (some none))), x (some none)), x none)
  left_inv _ := rfl
  right_inv x := by
    funext i
    rcases i with _ | i
    · rfl
    rcases i with _ | i
    · rfl
    rcases i with _ | i <;> rfl

noncomputable def torusSlice {ι R : Type} [Fintype ι] [CommRing R]
    (G : MvPolynomial (Option ι) R) : MvPolynomial (Option (Option ι)) R :=
  ((∏ i : ι, X (some (some i))) * X (some none) - 1) * X none + liftPoly G

noncomputable def value {ι K : Type} [Fintype ι] [Field K]
    (G : MvPolynomial (Option ι) K) (p : Base ι K × K) : K :=
  ((∏ i, p.1.1 i) * p.1.2 - 1) * p.2 + eval (extendPt p.1.1 p.1.2) G

private theorem map_shape {ι R K : Type} [Fintype ι] [CommRing R] [CommRing K]
    (h : R →+* K) (G : MvPolynomial (Option ι) R) :
    map h (liftPoly (torusSlice G)) = liftPoly (torusSlice (map h G)) := by
  simp only [liftPoly, torusSlice, map_subst, map_add, map_mul, map_sub, map_one, map_prod, map_X]

private theorem eval_shape {ι K : Type} [Fintype ι] [Field K]
    (g : MvPolynomial (Option ι) K) (p : (Base ι K × K) × K) :
    eval (pack p) (liftPoly (torusSlice g)) = value g p.1 := by
  simp only [liftPoly, torusSlice, eval_subst, map_add, map_mul, map_sub, map_one, map_prod, eval_X]
  rfl

theorem specialization_count {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Option (Option ι)) ℂ)
    (G : MvPolynomial (Option ι) ℂ) (hs : e Polynomial.X = torusSlice G) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (g : MvPolynomial (Option ι) K),
      Fintype.card {p : Base ι K × K // value g p = 0} = Fintype.card (Base ι K) := by
  classical
  obtain ⟨u, hu0, hu⟩ := slice_swap e
  let S := (Finset.univ.biUnion fun i => (u i).coeffs) ∪ G.coeffs
  let B := Algebra.adjoin ℤ (S : Set ℂ)
  haveI : Algebra.FiniteType ℤ B := B.fg_iff_finiteType.mp ⟨S, rfl⟩
  have hlift {α : Type} (p : MvPolynomial α ℂ) (hp : ∀ c ∈ p.coeffs, c ∈ S) :
      ∃ q : MvPolynomial α B, map B.val.toRingHom q = p := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    exact ⟨⟨c, Algebra.subset_adjoin (hp c hc)⟩, rfl⟩
  choose v hv using fun i => hlift (u i) (fun c hc =>
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩))
  obtain ⟨g, hg⟩ := hlift G (fun c hc => Finset.mem_union_right _ hc)
  have hinj := MvPolynomial.map_injective (σ := V ι) B.val.toRingHom Subtype.val_injective
  have hvv (i : V ι) : aeval v (v i) = X i := by
    apply hinj
    rw [map_subst, show (fun j => map B.val.toRingHom (v j)) = u from funext hv, hv, hu, map_X]
  have hvs : v none = liftPoly (torusSlice g) := by
    apply hinj
    rw [hv, hu0, hs, map_shape, hg]
  obtain ⟨K, iK, fK, ⟨φ⟩⟩ := finite_residue B
  letI := iK
  letI := fK
  let w := fun i => map φ (v i)
  have hw (i : V ι) : aeval w (w i) = X i := by
    rw [← map_X (f := φ) i, ← hvv i, map_subst]
  let T := fun (x : V ι → K) i => eval x (w i)
  have hT (x : V ι → K) : T (T x) = x := by
    funext i
    change eval (fun j => eval x (w j)) (w i) = x i
    rw [← eval_subst, hw, eval_X]
  let E : (V ι → K) ≃ (V ι → K) := ⟨T, T, hT, hT⟩
  let d := (pack (ι := ι) (K := K)).trans (E.trans pack.symm)
  have hd (p : (Base ι K × K) × K) : (d p).2 = value (map φ g) p.1 := by
    change eval (pack p) (map φ (v none)) = _
    rw [hvs, map_shape, eval_shape]
  have H := swap_count (value (map φ g)) d.symm (fun p =>
    (hd (d.symm p)).symm.trans (congrArg (fun z : (Base ι K × K) × K => z.2) (d.apply_symm_apply p)))
  rw [Fintype.card_prod] at H
  refine ⟨K, iK, fK, inferInstance, map φ g, ?_⟩
  exact mul_right_cancel₀ (Nat.ne_of_gt Fintype.card_pos) H.symm

private theorem card_indicator {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p] :
    Fintype.card {x // p x} = ∑ x, if p x then 1 else 0 := by
  classical
  calc
    _ = (Finset.univ.filter p).card := Fintype.card_of_subtype _ (by simp)
    _ = _ := by simp

private theorem linear_count {K : Type} [Field K] [Fintype K] [DecidableEq K] (a b : K) :
    Fintype.card {y : K // a*y+b=0} + (if a=0 then 1 else 0) =
      1 + Fintype.card K * (if a=0 ∧ b=0 then 1 else 0) := by
  rw [card_indicator]
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0 <;> simp [hb, Nat.add_comm]
  · have he (y : K) : a*y+b=0 ↔ y=(-b)/a := by
      rw [eq_div_iff ha]
      constructor <;> intro h <;> linear_combination h
    simp [he, ha]

theorem hypersurface_count {X K : Type} [Fintype X] [Field K] [Fintype K] [DecidableEq K]
    (F G : X → K) :
    Fintype.card {p : X × K // F p.1 * p.2 + G p.1 = 0} +
      Fintype.card {x : X // F x = 0} =
    Fintype.card X + Fintype.card K * Fintype.card {x : X // F x = 0 ∧ G x = 0} := by
  classical
  let e : {p : X × K // F p.1 * p.2 + G p.1 = 0} ≃
      (Σ x : X, {y : K // F x * y + G x = 0}) :=
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p => ⟨(p.1,p.2.1), p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, card_indicator (fun x => F x = 0),
    card_indicator (fun x => F x = 0 ∧ G x = 0), Finset.mul_sum]
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    using Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => linear_count (F x) (G x))

theorem torus_card {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K]
    [DecidableEq K] :
    Fintype.card {p : (ι → K) × K // (∏ i, p.1 i) * p.2 - 1 = 0} =
      (Fintype.card K - 1) ^ Fintype.card ι := by
  classical
  let e : {p : (ι → K) × K // (∏ i, p.1 i) * p.2 - 1 = 0} ≃ (ι → Kˣ) :=
    { toFun := fun p i => Units.mk0 (p.1.1 i) (by
        intro hi
        have hp := sub_eq_zero.mp p.2
        have hz : (∏ j, p.1.1 j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
        simp [hz] at hp)
      invFun := fun u => ⟨(fun i => (u i : K), (∏ i, (u i : K))⁻¹), by
        have hn : (∏ i, (u i : K)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
        simp [hn]⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change (∏ i, p.1.1 i)⁻¹ = p.1.2
          have hp := sub_eq_zero.mp p.2
          have hn : (∏ i, p.1.1 i) ≠ 0 := by intro h; simp [h] at hp
          apply mul_left_cancel₀ hn
          simpa [hn] using hp.symm
      right_inv := fun _ => by ext; rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_units]

theorem no_torus_slice {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Option (Option ι)) ℂ)
    (G : MvPolynomial (Option ι) ℂ) : e Polynomial.X ≠ torusSlice G := by
  intro hs
  obtain ⟨K, iK, fK, dK, g, he⟩ := specialization_count e G hs
  letI := iK
  letI := fK
  letI := dK
  let F : Base ι K → K := fun x => (∏ i, x.1 i) * x.2 - 1
  let G' : Base ι K → K := fun x => eval (extendPt x.1 x.2) g
  have h := hypersurface_count F G'
  change Fintype.card {p : Base ι K × K // F p.1 * p.2 + G' p.1 = 0} = _ at he
  rw [he, Nat.add_left_cancel_iff] at h
  have ht := torus_card (ι := ι) (K := K)
  change Fintype.card {p // F p = 0} = _ at ht
  have hdv : Fintype.card K ∣ (Fintype.card K - 1) ^ Fintype.card ι :=
    ⟨_, ht.symm.trans h⟩
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (ne_of_gt hq)
  have hd : p ∣ Fintype.card K - 1 := hp.dvd_of_dvd_pow (hpq.trans hdv)
  have hn := Nat.dvd_sub hpq hd
  rw [show Fintype.card K - (Fintype.card K - 1) = 1 by omega] at hn
  exact hp.not_dvd_one hn

end TorusDescent
```

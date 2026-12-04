```lean
open MvPolynomial

noncomputable section

set_option maxHeartbeats 1800000

private abbrev CurveSpace (K : Type) [Field K] (n : ℕ) :=
  MvPolynomial (Fin (n + 1)) K

private theorem curve_pos {K : Type} [Field K] {n : ℕ} {f : CurveSpace K n}
    (hf : f ≠ 0) (hu : ¬ IsUnit f) : 0 < f.totalDegree := by
  by_contra! h
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have hc : f.coeff 0 ≠ 0 := fun h => hf (he.trans (by simp [h]))
  apply hu
  simpa only [← he] using (isUnit_iff_ne_zero.mpr hc).map (C : K →+* CurveSpace K n)

private def curvePrepend {α : Type} {n : ℕ} (x : α) (f : Fin n → α) :
    Fin (n + 1) → α
  | ⟨0, _⟩ => x
  | ⟨j + 1, hj⟩ => f ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private theorem curve_cons_steps {α : Type} [Preorder α] {n : ℕ}
    (f : Fin (n + 1) → α) (h : ∀ i : Fin n, f i.castSucc < f i.succ)
    (x : α) (hx : x < f 0) :
    ∀ i : Fin (n + 1), curvePrepend x f i.castSucc < curvePrepend x f i.succ := by
  rintro ⟨j, hj⟩
  cases j with
  | zero => exact hx
  | succ j => exact h ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private theorem curve_flag_principal {K : Type} [Field K] (n : ℕ)
    (flag : Fin (n + 1) → PrimeSpectrum (CurveSpace K n))
    (steps : ∀ i : Fin n, flag i.castSucc < flag i.succ) :
    ∃ f ∈ (flag 0).asIdeal, ∀ b ∈ (flag 0).asIdeal, f ∣ b := by
  classical
  let I := (flag 0).asIdeal
  have hI : I.IsPrime := (flag 0).isPrime
  by_cases hex : ∃ k : ℕ, ∃ f ∈ I, f ≠ 0 ∧ f.totalDegree = k
  · obtain ⟨f, hf, hf0, hd⟩ := Nat.find_spec hex
    have hmin (g : CurveSpace K n) (hg : g ∈ I) (hg0 : g ≠ 0) :
        f.totalDegree ≤ g.totalDegree := by
      rw [hd]
      exact Nat.find_min' hex ⟨g, hg, hg0, rfl⟩
    have hir : Irreducible f := by
      refine ⟨fun hu => hI.ne_top (I.eq_top_of_isUnit_mem hf hu), ?_⟩
      intro a b hab
      by_contra! hn
      have ha : a ≠ 0 := by intro h; simp [hab, h] at hf0
      have hb : b ≠ 0 := by intro h; simp [hab, h] at hf0
      have hdab := MvPolynomial.totalDegree_mul_of_isDomain ha hb
      rw [← hab] at hdab
      have hapos := curve_pos ha hn.1
      have hbpos := curve_pos hb hn.2
      rcases hI.mem_or_mem (show a * b ∈ I from hab ▸ hf) with hm | hm
      · have := hmin a hm ha
        omega
      · have := hmin b hm hb
        omega
    let L : Ideal (CurveSpace K n) := Ideal.span {f}
    have hfL : f ∈ L := Ideal.subset_span (by simp)
    have hL0 : (⊥ : Ideal (CurveSpace K n)) < L := by
      apply bot_lt_iff_ne_bot.mpr
      intro he
      rw [he] at hfL
      exact hf0 hfL
    have hL : L.IsPrime := (Ideal.span_singleton_prime hf0).mpr hir.prime
    have hLI : L ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)
    have heq : L = I := by
      by_contra hn
      let t : PrimeSpectrum (CurveSpace K n) := ⟨L, hL⟩
      let z : PrimeSpectrum (CurveSpace K n) := ⟨⊥, inferInstance⟩
      have ht : t < flag 0 := show L < I from lt_of_le_of_ne hLI hn
      have hz : z < curvePrepend t flag 0 := hL0
      let c : LTSeries (PrimeSpectrum (CurveSpace K n)) :=
        { length := n + 2
          toFun := curvePrepend z (curvePrepend t flag)
          step := curve_cons_steps _ (curve_cons_steps flag steps t ht) z hz }
      have hb : ((n + 2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (CurveSpace K n) :=
        le_iSup_of_le c (by rfl)
      have hdimen : ringKrullDim (CurveSpace K n) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
        simp [CurveSpace, MvPolynomial.ringKrullDim_of_isNoetherianRing]
      rw [hdimen] at hb
      have himp : n + 2 ≤ n + 1 := by
        first
        | exact WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hb)
        | exact_mod_cast hb
      omega
    refine ⟨f, hf, fun b hb => Ideal.mem_span_singleton.mp ?_⟩
    change b ∈ L
    rw [heq]
    exact hb
  · refine ⟨0, I.zero_mem, fun b hb => ?_⟩
    by_cases h : b = 0
    · simp [h]
    · exact (hex ⟨_, b, hb, h, rfl⟩).elim

private theorem curve_ker_prime {R S : Type} [CommRing R] [CommRing S] [IsDomain S]
    (F : R →+* S) : (RingHom.ker F).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : (1 : R) ∈ RingHom.ker F := by rw [h]; exact Submodule.mem_top
    exact one_ne_zero ((map_one F).symm.trans (show F 1 = 0 from h1))
  · intro a b hab
    change F a = 0 ∨ F b = 0
    exact mul_eq_zero.mp ((map_mul F a b).symm.trans (show F (a * b) = 0 from hab))

private theorem curve_fiber_principal {K : Type} [Field K] {n : ℕ}
    (F : CurveSpace K n →+* MvPolynomial (Fin n) K)
    (t : Fin n → CurveSpace K n) (ht : ∀ j, F (t j) = X j) :
    ∃ f ∈ RingHom.ker F, ∀ b ∈ RingHom.ker F, f ∣ b := by
  classical
  let T := MvPolynomial (Fin n) K
  let H (k : ℕ) : T →ₐ[K] T := aeval fun j => if j.val < k then 0 else X j
  have hX (k : ℕ) (j : Fin n) : H k (X j) = if j.val < k then 0 else X j :=
    aeval_X _ _
  have hcomp (k : ℕ) : (H (k + 1)).comp (H k) = H (k + 1) := by
    apply MvPolynomial.algHom_ext
    intro j
    change H (k + 1) (H k (X j)) = H (k + 1) (X j)
    by_cases h : j.val < k
    · simp [hX, h, Nat.lt_succ_of_lt h]
    · simp [hX, h]
  let J (k : ℕ) := RingHom.ker ((H k).toRingHom.comp F)
  have hJ (i : Fin n) : J i.val < J (i.val + 1) := by
    refine lt_of_le_of_ne (fun p hp => ?_) ?_
    · have he := DFunLike.congr_fun (hcomp i.val) (F p)
      change H (i.val + 1) (H i.val (F p)) = H (i.val + 1) (F p) at he
      change H (i.val + 1) (F p) = 0
      rw [← he, show H i.val (F p) = 0 from hp, map_zero]
    · intro he
      have hm : t i ∈ J (i.val + 1) := by
        change H (i.val + 1) (F (t i)) = 0
        simp [ht, hX]
      rw [← he] at hm
      have hz : H i.val (F (t i)) = 0 := hm
      have hx : (X i : T) = 0 := by simpa [ht, hX] using hz
      have h10 : (1 : K) = 0 := by
        simpa only [MvPolynomial.eval_X, map_zero] using
          congrArg (MvPolynomial.eval (fun _ : Fin n => (1 : K))) hx
      exact one_ne_zero h10
  let flag (i : Fin (n + 1)) : PrimeSpectrum (CurveSpace K n) :=
    ⟨J i.val, curve_ker_prime _⟩
  obtain ⟨f, hf, hd⟩ := curve_flag_principal n flag (fun i => hJ i)
  have h0 : H 0 = AlgHom.id K T := by
    apply MvPolynomial.algHom_ext
    intro j
    change H 0 (X j) = X j
    simp [hX]
  have hJ0 : J 0 = RingHom.ker F := by
    ext a
    change H 0 (F a) = 0 ↔ F a = 0
    rw [h0] <;> rfl
  change f ∈ J 0 at hf
  change ∀ b ∈ J 0, f ∣ b at hd
  rw [hJ0] at hf hd
  exact ⟨f, hf, hd⟩

private theorem curve_hopfian {R : Type} [CommRing R] [IsNoetherianRing R]
    (F : R →+* R) (hs : Function.Surjective F) : Function.Injective F := by
  have hmono : StrictMono (Ideal.comap F) := by
    intro U V hUV
    refine lt_of_le_of_ne (fun _ ha => hUV.le ha) ?_
    intro h
    apply hUV.ne
    ext t
    obtain ⟨a, rfl⟩ := hs t
    exact SetLike.ext_iff.mp h a
  have hw : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) := IsNoetherian.wellFoundedGT
  have hn (U : Ideal R) : ¬ U < Ideal.comap F U := by
    induction U using hw.induction with
    | h U ih => exact fun h => ih _ h (hmono h)
  have hbot : Ideal.comap F ⊥ = ⊥ := by
    by_contra hh
    exact hn ⊥ (bot_lt_iff_ne_bot.mpr hh)
  intro a b hab
  have hh : a - b ∈ Ideal.comap F ⊥ := by
    change F (a - b) = 0
    simp [hab]
  rw [hbot] at hh
  exact sub_eq_zero.mp hh

theorem stable_cancellation_one_over_field (K : Type) [Field K] (n : ℕ)
    (A : Type) [CommRing A] [Algebra K A]
    (e : MvPolynomial (Fin n) A ≃ₐ[K] MvPolynomial (Fin (n + 1)) K) :
    Nonempty (A ≃ₐ[K] MvPolynomial (Fin 1) K) := by
  classical
  let ι : A →ₐ[K] CurveSpace K n := e.toAlgHom.comp (IsScalarTower.toAlgHom K A _)
  have hi : Function.Injective ι := by
    intro a b h
    change e (C a) = e (C b) at h
    exact MvPolynomial.C_injective (Fin n) A (e.injective h)
  let ε : CurveSpace K n →ₐ[K] K := MvPolynomial.aeval (fun _ => 0)
  let χ := ε.comp ι
  let F : CurveSpace K n →+* MvPolynomial (Fin n) K :=
    (MvPolynomial.map χ.toRingHom).comp e.symm.toAlgHom.toRingHom
  obtain ⟨f, hf, hdiv⟩ := curve_fiber_principal F (fun i => e (X i)) (by
    intro i
    change MvPolynomial.map χ.toRingHom (e.symm (e (X i))) = X i
    simp)
  let ρ : MvPolynomial (Fin n) A →+* A := MvPolynomial.eval (fun _ => 0)
  let p := ρ (e.symm f)
  have hnat (q : MvPolynomial (Fin n) A) :
      χ (ρ q) = MvPolynomial.eval (fun _ => (0 : K)) (MvPolynomial.map χ.toRingHom q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simp [ρ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a i ha => simp [ρ]
  have hp : χ p = 0 := by
    calc
      χ p = MvPolynomial.eval (fun _ => (0 : K)) (F f) := hnat _
      _ = 0 := by rw [show F f = 0 from hf, map_zero]
  have hcoeff (a : A) : p ∣ a - algebraMap K A (χ a) := by
    let d := a - algebraMap K A (χ a)
    have hd : χ d = 0 := by simp [d]
    have hmem : ι d ∈ RingHom.ker F := by
      change MvPolynomial.map χ.toRingHom (e.symm (e (C d))) = 0
      rw [e.symm_apply_apply, MvPolynomial.map_C, show χ.toRingHom d = 0 from hd, map_zero]
    obtain ⟨q, hq⟩ := hdiv _ hmem
    change e (C d) = f * q at hq
    have hh : C d = e.symm f * e.symm q := by
      simpa only [e.symm_apply_apply, map_mul] using congrArg e.symm hq
    refine ⟨ρ (e.symm q), ?_⟩
    change d = ρ (e.symm f) * ρ (e.symm q)
    simpa [ρ] using congrArg ρ hh
  let g : MvPolynomial (Fin 1) K →ₐ[K] A := aeval fun _ => p
  have hgen : ∀ k (a : A), (ι a).totalDegree = k → ∃ z, g z = a := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih a hk
    by_cases ha : a = algebraMap K A (χ a)
    · exact ⟨C (χ a), (g.commutes _).trans ha.symm⟩
    obtain ⟨b, hb⟩ := hcoeff a
    have hne : ι p * ι b ≠ 0 := by
      rw [← map_mul, ← hb]
      intro hh
      exact ha (sub_eq_zero.mp (hi (hh.trans (map_zero ι).symm)))
    have hp0 : ι p ≠ 0 := fun h => hne (by simp [h])
    have hb0 : ι b ≠ 0 := fun h => hne (by simp [h])
    have hpu : ¬ IsUnit (ι p) := by
      intro hu
      have hh := hu.map ε.toRingHom
      change IsUnit (χ p) at hh
      simp [hp] at hh
    have hpos := curve_pos hp0 hpu
    have hd := MvPolynomial.totalDegree_mul_of_isDomain hp0 hb0
    have hle : (ι p * ι b).totalDegree ≤ (ι a).totalDegree := by
      rw [← map_mul, ← hb, map_sub, ι.commutes]
      change (ι a - C (χ a)).totalDegree ≤ _
      simpa [sub_eq_add_neg, map_neg] using MvPolynomial.totalDegree_add (ι a) (C (-χ a))
    obtain ⟨u, hu⟩ := ih (ι b).totalDegree (by omega) b rfl
    refine ⟨C (χ a) + X 0 * u, ?_⟩
    have hgC : g (C (χ a)) = algebraMap K A (χ a) := g.commutes _
    have hgX : g (X 0) = p := MvPolynomial.aeval_X _ _
    rw [map_add, map_mul, hgC, hgX, hu, ← hb]
    abel
  have hg : Function.Surjective g := fun a => hgen _ a rfl
  let E₁ : CurveSpace K n ≃ₐ[K] MvPolynomial (Fin n ⊕ Fin 1) K :=
    MvPolynomial.renameEquiv K (finSumFinEquiv : (Fin n ⊕ Fin 1) ≃ Fin (n + 1)).symm
  let E₂ : MvPolynomial (Fin n ⊕ Fin 1) K ≃ₐ[K]
      MvPolynomial (Fin n) (MvPolynomial (Fin 1) K) := by
    first
    | exact MvPolynomial.sumAlgEquiv _ _ _
    | exact MvPolynomial.sumAlgEquiv _ _
    | exact MvPolynomial.sumAlgEquiv _
  let E := E₁.trans E₂
  let m : MvPolynomial (Fin n) (MvPolynomial (Fin 1) K) →+* MvPolynomial (Fin n) A :=
    MvPolynomial.map g.toRingHom
  have hm : Function.Surjective m := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨b, hb⟩ := hg a
      refine ⟨C b, ?_⟩
      change MvPolynomial.map g.toRingHom (C b) = C a
      rw [MvPolynomial.map_C, show g.toRingHom b = a from hb]
    | add p q hp hq =>
      obtain ⟨x, rfl⟩ := hp
      obtain ⟨y, rfl⟩ := hq
      exact ⟨x + y, map_add m _ _⟩
    | mul_X q i hq =>
      obtain ⟨x, rfl⟩ := hq
      exact ⟨x * X i, by simp [m]⟩
  let G := e.toAlgHom.toRingHom.comp (m.comp E.toAlgHom.toRingHom)
  have hG := curve_hopfian G (e.surjective.comp (hm.comp E.surjective))
  have hmi : Function.Injective m := by
    intro x y h
    apply E.symm.injective
    apply hG
    change e (m (E (E.symm x))) = e (m (E (E.symm y)))
    simp only [E.apply_symm_apply, h]
  have hgi : Function.Injective g := by
    intro a b hab
    apply MvPolynomial.C_injective (Fin n) (MvPolynomial (Fin 1) K)
    apply hmi
    change MvPolynomial.map g.toRingHom (C a) = MvPolynomial.map g.toRingHom (C b)
    rw [MvPolynomial.map_C, MvPolynomial.map_C, show g.toRingHom a = g.toRingHom b from hab]
  exact ⟨(AlgEquiv.ofBijective g ⟨hgi, hg⟩).symm⟩

theorem stable_cancellation_one_unrestricted (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
    (e : MvPolynomial (Fin n) A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) :=
  stable_cancellation_one_over_field ℂ n A e

end
```

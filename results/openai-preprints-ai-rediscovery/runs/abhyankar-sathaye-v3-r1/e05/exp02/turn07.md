```lean
open scoped Polynomial

private abbrev LinePlane := (ℂ[X])[X]

private theorem degree_zero_of_dvd_base {g : LinePlane} {r : ℂ[X]}
    (hr : r ≠ 0) (hd : g ∣ Polynomial.C r) : g.natDegree = 0 := by
  have hr' : Polynomial.C r ≠ (0 : LinePlane) := by simpa using hr
  simpa using Polynomial.natDegree_le_of_dvd hd hr'

private theorem parallel_factor_degree (g : LinePlane)
    (h : g ∣ Polynomial.C (Polynomial.X : ℂ[X]) ∨
      IsCoprime (Polynomial.C (Polynomial.X : ℂ[X])) g ∧
        Nonempty ((LinePlane ⧸ Ideal.span {g}) ≃ₐ[ℂ] ℂ[X])) :
    g.natDegree = 0 := by
  rcases h with hd | ⟨⟨a, b, hab⟩, ⟨e⟩⟩
  · exact degree_zero_of_dvd_base Polynomial.X_ne_zero hd
  let u : LinePlane := Polynomial.C Polynomial.X
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {g})
  let ψ := e.toAlgHom.comp q
  have hq : q g = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hg : ψ g = 0 := by
    change e (q g) = 0
    rw [hq, map_zero]
  change a * u + b * g = 1 at hab
  have he := congrArg ψ hab
  rw [map_add, map_mul, map_mul, hg, mul_zero, add_zero, map_one] at he
  have hu : IsUnit (ψ a * ψ u) := he.symm ▸ isUnit_one
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp (isUnit_of_mul_isUnit_right hu)
  have hconst : ψ (Polynomial.C (Polynomial.C c)) = Polynomial.C c := ψ.commutes c
  have hres : q u = q (Polynomial.C (Polynomial.C c)) :=
    e.injective (hc.symm.trans hconst.symm)
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hres)
  change g ∣ Polynomial.C (Polynomial.X : ℂ[X]) - Polynomial.C (Polynomial.C c) at hd
  rw [← map_sub] at hd
  exact degree_zero_of_dvd_base (Polynomial.X_sub_C_ne_zero c) hd

set_option maxHeartbeats 800000 in
theorem straighten_disjoint_line_factors (A : (ℂ[X])[X])
    (h : ∀ g : (ℂ[X])[X], Irreducible g → g ∣ A →
      g ∣ Polynomial.C (Polynomial.X : ℂ[X]) ∨
        IsCoprime (Polynomial.C (Polynomial.X : ℂ[X])) g ∧
          Nonempty ((((ℂ[X])[X]) ⧸ Ideal.span {g}) ≃ₐ[ℂ] ℂ[X])) :
    ∃ k : ℂ[X], A = Polynomial.C k := by
  suffices H : ∀ s : LinePlane, s ∣ A → s.natDegree = 0 from
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero (H A dvd_rfl)⟩
  intro s
  induction s using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit s hs =>
    obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp hs
    rw [← hr]
    simp
  | mul s i hs hi ih =>
    intro hd
    have hiA : i ∣ A := (dvd_mul_right i s).trans hd
    have hsA : s ∣ A := (dvd_mul_left s i).trans hd
    have hi0 := parallel_factor_degree i (h i hi hiA)
    have hs0 := ih hsA
    exact Nat.eq_zero_of_le_zero (calc
      (i * s).natDegree ≤ i.natDegree + s.natDegree := Polynomial.natDegree_mul_le
      _ = 0 := by rw [hi0, hs0])

theorem affine_of_cylinder_line (g : ℂ[X]) (hg : g ≠ 0)
    (h : Nonempty ((((ℂ[X])[X]) ⧸ Ideal.span {Polynomial.C g}) ≃ₐ[ℂ] ℂ[X])) :
    ∃ b c : ℂ, b ≠ 0 ∧ g = Polynomial.C b * Polynomial.X + Polynomial.C c := by
  obtain ⟨e⟩ := h
  have hC : (Polynomial.C g : LinePlane) ≠ 0 := by simpa using hg
  have hp := (Ideal.Quotient.isDomain_iff_prime (Ideal.span {(Polynomial.C g : LinePlane)})).mp
    (Function.Injective.isDomain e e.injective)
  have hi := ((Ideal.span_singleton_prime hC).mp hp).irreducible
  have hn : g.natDegree ≠ 0 := by
    intro hz
    obtain ⟨c, rfl⟩ : ∃ c : ℂ, g = Polynomial.C c :=
      ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hz⟩
    have hc : c ≠ 0 := fun h0 => hg (by rw [h0, map_zero])
    exact hi.not_isUnit (((isUnit_iff_ne_zero.mpr hc).map (Polynomial.C (R := ℂ))).map Polynomial.C)
  have hd : g.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hg]
    exact_mod_cast hn
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root g hd
  obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have he : (Polynomial.C g : LinePlane) =
      Polynomial.C (Polynomial.X - Polynomial.C a) * Polynomial.C s := by rw [hs, map_mul]
  have hnu : ¬ IsUnit (Polynomial.C (Polynomial.X - Polynomial.C a) : LinePlane) := by
    intro hu
    have hu' := (hu.map (Polynomial.evalRingHom (0 : ℂ[X]))).map (Polynomial.evalRingHom a)
    simpa using hu'
  have hu := ((irreducible_iff.mp hi).2 _ _ he).resolve_left hnu
  have hs' : IsUnit s := by simpa using hu.map (Polynomial.evalRingHom (0 : ℂ[X]))
  obtain ⟨b, hb, hb'⟩ := Polynomial.isUnit_iff.mp hs'
  refine ⟨b, -(a * b), hb.ne_zero, ?_⟩
  rw [hs, ← hb', map_neg, map_mul]
  ring
```

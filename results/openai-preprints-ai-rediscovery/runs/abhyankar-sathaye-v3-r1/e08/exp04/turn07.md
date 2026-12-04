```lean
open MvPolynomial

theorem exchange_axis_chart {S : Type*} [CommRing S] [Algebra ℂ S]
    (i j : Fin 2) (hij : i ≠ j) {F : MvPolynomial (Fin 3) ℂ}
    (Q : MvPolynomial (Fin 3) ℂ) (hform : F = X 0 - X i.succ * X j.succ * Q)
    (e : (MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] S) :
    ∃ d : (S ⧸ Ideal.span {e (Ideal.Quotient.mk _ (X i.succ))}) ≃ₐ[ℂ]
        MvPolynomial (Fin 1) ℂ,
      d (Ideal.Quotient.mk _ (e (Ideal.Quotient.mk _ (X j.succ)))) = X 0 := by
  let I := Ideal.span {F}
  let π := Ideal.Quotient.mkₐ ℂ I
  let q := e.toAlgHom.comp π
  let J := Ideal.span {q (X i.succ)}
  let p := Ideal.Quotient.mkₐ ℂ J
  let h := p.comp q
  let r : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ :=
    aeval (fun l => if l = j.succ then X 0 else 0)
  have rg (l : Fin 3) : r (X l) = (if l = j.succ then X 0 else 0) := aeval_X _ _
  have rz : r (X 0) = 0 := by rw [rg, if_neg (Ne.symm (Fin.succ_ne_zero j))]
  have rx : r (X i.succ) = 0 := by simp [rg, hij]
  have ry : r (X j.succ) = X 0 := by simp [rg]
  have rF : r F = 0 := by rw [hform, map_sub, map_mul, map_mul, rz, rx, zero_mul, zero_mul, sub_zero]
  have killI (v) (hv : v ∈ I) : r v = 0 := by
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hv
    rw [hu, map_mul, rF, zero_mul]
  let g := Ideal.Quotient.liftₐ I r killI
  have gπ (v) : g (π v) = r v :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I r killI) v
  let s := g.comp e.symm.toAlgHom
  have sq (v) : s (q v) = r v := by
    change g (e.symm (e (π v))) = r v
    rw [AlgEquiv.symm_apply_apply, gπ]
  have sx : s (q (X i.succ)) = 0 := (sq _).trans rx
  have killJ (v) (hv : v ∈ J) : s v = 0 := by
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hv
    rw [hu, map_mul, sx, zero_mul]
  let t := Ideal.Quotient.liftₐ J s killJ
  have tp (v) : t (p v) = s v :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp J s killJ) v
  have th (v) : t (h v) = r v := (tp _).trans (sq v)
  have hx : h (X i.succ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hz : h (X 0) = 0 := by
    have H : π F = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hF : h F = 0 := by change p (e (π F)) = 0; rw [H, map_zero, map_zero]
    simpa only [hform, map_sub, map_mul, hx, zero_mul, sub_zero] using hF
  let b : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] (S ⧸ J) := aeval (fun _ => h (X j.succ))
  have by' : b (X 0) = h (X j.succ) := aeval_X _ _
  have tb : t.comp b = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro l
    fin_cases l
    change t (b (X 0)) = X 0
    rw [by', th, ry]
  have br : b.comp r = h := by
    apply MvPolynomial.algHom_ext
    intro l
    change b (r (X l)) = h (X l)
    have allCases : ∀ (u v : Fin 2), u ≠ v → ∀ w : Fin 3,
        w = 0 ∨ w = u.succ ∨ w = v.succ := by decide
    rcases allCases i j hij l with eq | eq | eq
    · rw [eq, rz, map_zero, hz]
    · rw [eq, rx, map_zero, hx]
    · rw [eq, ry, by']
  have hs : Function.Surjective h :=
    (Ideal.Quotient.mkₐ_surjective ℂ J).comp (e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ I))
  have bt : b.comp t = AlgHom.id ℂ _ := by
    apply AlgHom.ext
    intro v
    obtain ⟨w, rfl⟩ := hs v
    change b (t (h w)) = h w
    rw [th]
    exact DFunLike.congr_fun br w
  exact ⟨AlgEquiv.ofAlgHom t b tb bt, (th _).trans ry⟩

theorem exchange_mate_generates (y : MvPolynomial (Fin 2) ℂ)
    (d : (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {y}) ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ)
    (hx : d (Ideal.Quotient.mk _ (X 1)) = X 0) :
    Function.Surjective (aeval ![y, X 1] :
      MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) := by
  let t := d.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {y}))
  let inc := rename (R := ℂ) (Fin.succ : Fin 1 → Fin 2)
  have ti : t.comp inc = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    change t (rename Fin.succ (X 0)) = X 0
    rw [rename_X]
    exact hx
  let v := t (X 0)
  have hy : y ∣ X 0 - inc v := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq.mp
    apply d.injective
    exact (DFunLike.congr_fun ti v).symm
  have hny : ¬ IsUnit y := by
    intro hu
    have hz : Ideal.Quotient.mk (Ideal.span {y}) y = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hh := hu.map t
    change IsUnit (d (Ideal.Quotient.mk _ y)) at hh
    rw [hz, map_zero] at hh
    exact not_isUnit_zero hh
  obtain ⟨φ, hφ⟩ := Problem.axis_affine_equiv (1 : ℂ) one_ne_zero v
  have hi : Irreducible (X 0 - inc v) := by
    simpa only [hφ, map_one, one_mul, inc] using
      (MulEquiv.irreducible_iff φ).mpr (prime_X (R := ℂ) (i := (0 : Fin 2))).irreducible
  obtain ⟨a, ha⟩ := hy
  have hd := (isUnit_iff_totalDegree_of_isReduced.mp
    ((hi.isUnit_or_isUnit ha).resolve_left hny)).2
  have hac := totalDegree_eq_zero_iff_eq_C.mp hd
  rw [hac] at ha
  let b : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := aeval ![y, X 1]
  have b0 : b (X 0) = y := aeval_X _ _
  have b1 : b (X 1) = X 1 := aeval_X _ _
  have bi : b.comp inc = inc := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    change b (rename Fin.succ (X 0)) = rename Fin.succ (X 0)
    rw [rename_X]
    exact b1
  let z := X 0 * C (a.coeff 0) + inc v
  have bz : b z = X 0 := by
    change b (_ * _ + _) = X 0
    rw [map_add, map_mul, b0, show b (C (a.coeff 0)) = C (a.coeff 0) from b.commutes _,
      show b (inc v) = inc v from DFunLike.congr_fun bi v]
    exact (sub_eq_iff_eq_add.mp ha).symm
  let s : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := aeval ![z, X 1]
  have s0 : s (X 0) = z := aeval_X _ _
  have s1 : s (X 1) = X 1 := aeval_X _ _
  have bs : b.comp s = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact (congrArg b s0).trans bz
    · exact (congrArg b s1).trans b1
  exact fun p => ⟨s p, DFunLike.congr_fun bs p⟩

theorem exchange_graph_of_plane_case
    (plane : ∀ g : MvPolynomial (Fin 2) ℂ, QuotientIsPolynomialRing 2 g → IsCoordinate 2 g)
    (Q : MvPolynomial (Fin 3) ℂ)
    (hF : QuotientIsPolynomialRing 3 (X 0 - X 1 * X 2 * Q)) :
    ∃ v : MvPolynomial (Fin 2) ℂ,
      X 0 - X 1 * X 2 * Q ∣ X 0 - rename Fin.succ v := by
  let F : MvPolynomial (Fin 3) ℂ := X 0 - X 1 * X 2 * Q
  let I := Ideal.span {F}
  let π := Ideal.Quotient.mkₐ ℂ I
  obtain ⟨e⟩ := hF
  have rev : F = X 0 - X (1 : Fin 2).succ * X (0 : Fin 2).succ * Q := by
    change X 0 - X 1 * X 2 * Q = X 0 - X 2 * X 1 * Q
    rw [mul_comm (X (1 : Fin 3)) (X 2)]
  obtain ⟨d, _⟩ := exchange_axis_chart 1 0 (by decide) Q rev e
  obtain ⟨φ, k, hk⟩ := plane (e (π (X 2))) ⟨d⟩
  let m := renameEquiv ℂ (Equiv.swap k (1 : Fin 2))
  let E := (e.trans φ.symm).trans m
  let q := E.toAlgHom.comp π
  have h2 : q (X 2) = X 1 := by
    change m (φ.symm (e (π (X 2)))) = X 1
    rw [← hk, AlgEquiv.symm_apply_apply]
    change rename (Equiv.swap k 1) (X k) = X 1
    simp
  obtain ⟨D, hD⟩ := exchange_axis_chart 0 1 (by decide) Q (show F = _ from rfl) E
  let y := q (X 1)
  change D (Ideal.Quotient.mk _ (q (X 2))) = X 0 at hD
  rw [h2] at hD
  let b : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := aeval ![y, X 1]
  have hs : Function.Surjective b := exchange_mate_generates y D hD
  let inc := rename (R := ℂ) (Fin.succ : Fin 2 → Fin 3)
  have hb : q.comp inc = b := by
    apply MvPolynomial.algHom_ext
    intro i
    change q (rename Fin.succ (X i)) = b (X i)
    rw [rename_X]
    fin_cases i
    · exact (show b (X 0) = y from aeval_X _ _).symm
    · exact h2.trans (show b (X 1) = X 1 from aeval_X _ _).symm
  obtain ⟨v, hv⟩ := hs (q (X 0))
  have hvq : q (X 0) = q (inc v) := hv.symm.trans (DFunLike.congr_fun hb v).symm
  have hπ : π (X 0) = π (inc v) := E.injective hvq
  exact ⟨v, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hπ)⟩

theorem exchange_coordinate_of_plane_case
    (plane : ∀ g : MvPolynomial (Fin 2) ℂ, QuotientIsPolynomialRing 2 g → IsCoordinate 2 g)
    (Q : MvPolynomial (Fin 3) ℂ)
    (hF : QuotientIsPolynomialRing 3 (X 0 - X 1 * X 2 * Q)) :
    IsCoordinate 3 (X 0 - X 1 * X 2 * Q) := by
  obtain ⟨v, hv⟩ := exchange_graph_of_plane_case plane Q hF
  have hi := Problem.allFibers_irreducible (n := 3) (by decide) hF 0
  exact Problem.axis_coordinate_of_dvd_graph _ v (by simpa using hi.not_isUnit) hv

theorem exchange_tail_of_graph (Q : MvPolynomial (Fin 3) ℂ) (v : MvPolynomial (Fin 2) ℂ)
    (hv : X 0 - X 1 * X 2 * Q ∣ X 0 - rename Fin.succ v) :
    ∃ u : MvPolynomial (Fin 2) ℂ, Q = rename Fin.succ u := by
  let inc := rename (R := ℂ) (Fin.succ : Fin 2 → Fin 3)
  let ρ (c : ℂ) : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ := aeval ![c, 0, 0]
  have r0 (c : ℂ) : ρ c (X 0) = c := aeval_X _ _
  have r1 (c : ℂ) : ρ c (X 1) = 0 := aeval_X _ _
  have r2 (c : ℂ) : ρ c (X 2) = 0 := aeval_X _ _
  have rF (c : ℂ) : ρ c (X 0 - X 1 * X 2 * Q) = c := by
    simp only [map_sub, map_mul, r0, r1, zero_mul, sub_zero]
  have hn : ¬ IsUnit (X 0 - X 1 * X 2 * Q) := by
    intro hu
    have H := hu.map (ρ 0)
    rw [rF] at H
    exact not_isUnit_zero H
  obtain ⟨φ, hφ⟩ := Problem.axis_affine_equiv (1 : ℂ) one_ne_zero v
  have hi : Irreducible (X 0 - inc v) := by
    simpa only [hφ, map_one, one_mul, inc] using
      (MulEquiv.irreducible_iff φ).mpr (prime_X (R := ℂ) (i := (0 : Fin 3))).irreducible
  obtain ⟨k, hk⟩ := hv
  let α := k.coeff 0
  have hkc : k = C α := totalDegree_eq_zero_iff_eq_C.mp
    (isUnit_iff_totalDegree_of_isReduced.mp ((hi.isUnit_or_isUnit hk).resolve_left hn)).2
  have he : X 0 - inc v = (X 0 - X 1 * X 2 * Q) * C α :=
    hk.trans (congrArg (fun t => (X 0 - X 1 * X 2 * Q) * t) hkc)
  have compare' (c : ℂ) : c - ρ c (inc v) = c * α := by
    have h := congrArg (ρ c) he
    have hc : ρ c (C α) = α := (ρ c).commutes α
    rwa [map_sub, r0, map_mul, rF, hc] at h
  have same : (ρ 1).comp inc = (ρ 0).comp inc := by
    apply MvPolynomial.algHom_ext
    intro i
    change ρ 1 (rename Fin.succ (X i)) = ρ 0 (rename Fin.succ (X i))
    rw [rename_X]
    fin_cases i
    · exact (r1 1).trans (r1 0).symm
    · exact (r2 1).trans (r2 0).symm
  have hα : α = 1 := by
    have h₀ := compare' 0
    have h₁ := compare' 1
    rw [show ρ 1 (inc v) = ρ 0 (inc v) from DFunLike.congr_fun same v] at h₁
    linear_combination h₀ - h₁
  rw [hα, map_one, mul_one] at he
  have prodEq : X 1 * X 2 * Q = inc v := by linear_combination he
  let drop : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := aeval ![0, X 0, X 1]
  have d1 : drop (X 1) = X 0 := aeval_X _ _
  have d2 : drop (X 2) = X 1 := aeval_X _ _
  have di : drop.comp inc = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change drop (rename Fin.succ (X i)) = X i
    rw [rename_X]
    fin_cases i
    · exact d1
    · exact d2
  have baseEq : X 0 * X 1 * drop Q = v := by
    have h := congrArg drop prodEq
    rwa [map_mul, map_mul, d1, d2, show drop (inc v) = v from DFunLike.congr_fun di v] at h
  have nonzero : (X 1 * X 2 : MvPolynomial (Fin 3) ℂ) ≠ 0 :=
    mul_ne_zero prime_X.ne_zero prime_X.ne_zero
  refine ⟨drop Q, mul_left_cancel₀ nonzero ?_⟩
  calc
    X 1 * X 2 * Q = inc v := prodEq
    _ = inc (X 0 * X 1 * drop Q) := congrArg inc baseEq.symm
    _ = X 1 * X 2 * inc (drop Q) := by simp only [inc, map_mul, rename_X]

theorem exchange_tail_of_plane_case
    (plane : ∀ g : MvPolynomial (Fin 2) ℂ, QuotientIsPolynomialRing 2 g → IsCoordinate 2 g)
    (Q : MvPolynomial (Fin 3) ℂ)
    (hF : QuotientIsPolynomialRing 3 (X 0 - X 1 * X 2 * Q)) :
    ∃ u : MvPolynomial (Fin 2) ℂ, Q = rename Fin.succ u := by
  obtain ⟨v, hv⟩ := exchange_graph_of_plane_case plane Q hF
  exact exchange_tail_of_graph Q v hv
```

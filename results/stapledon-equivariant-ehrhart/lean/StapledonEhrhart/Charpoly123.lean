import StapledonEhrhart.Defs123

/-!
# Conjecture 12.3, proof step: the characteristic polynomial

det(I − t g) = (1 − t)^e Q(t) with e = rank F, Q(1) = det((1 − g)|_K) and Q(1) > 0
(`charpolyRev_factor`; positivity by the intermediate value theorem).
-/

namespace Stapledon123

open Finset Matrix Polynomial
open scoped Pointwise
open Stapledon122 (toReal polytope fixedLatticePoints ehrhartSeries phiSeries IsSetup)

section Mod_D1_Charpoly
namespace D1

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem charpolyRev_eval₂ {n : Type} [Fintype n] [DecidableEq n] {S : Type} [CommRing S]
    (f : ℤ →+* S) (M : Matrix n n ℤ) (c : S) :
    M.charpolyRev.eval₂ f c = (1 - c • M.map f).det := by
  rw [Matrix.charpolyRev, ← Polynomial.coe_eval₂RingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C]
  by_cases h : i = j
  · subst h; simp only [Matrix.one_apply_eq, Polynomial.eval₂_one]
  · simp only [Matrix.one_apply_ne h, Polynomial.eval₂_zero]

theorem charpolyRev_eq_of_conj {n : Type} [Fintype n] [DecidableEq n] (g P B : Matrix n n ℤ)
    (h : g * P = P * B) (hP : P.det ≠ 0) : g.charpolyRev = B.charpolyRev := by
  have key : g.charpolyRev * C P.det = C P.det * B.charpolyRev := by
    rw [Matrix.charpolyRev, Matrix.charpolyRev, RingHom.map_det, ← Matrix.det_mul,
      ← Matrix.det_mul]
    congr 1
    have h' : g.map C * P.map C = P.map C * B.map C := by
      rw [← Matrix.map_mul, h, Matrix.map_mul]
    simp only [RingHom.mapMatrix_apply]
    rw [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, h']
  have hC : (C P.det : ℤ[X]) ≠ 0 := Polynomial.C_ne_zero.mpr hP
  rw [mul_comm (C P.det)] at key
  exact mul_right_cancel₀ hC key

theorem charpolyRev_fromBlocks_one {k m : Type} [Fintype k] [DecidableEq k] [Fintype m]
    [DecidableEq m] (M : Matrix m m ℤ) :
    (Matrix.fromBlocks (1 : Matrix k k ℤ) 0 0 M).charpolyRev =
      (1 - X) ^ Fintype.card k * M.charpolyRev := by
  have hmat : (1 : Matrix (k ⊕ m) (k ⊕ m) ℤ[X]) - (X : ℤ[X]) • (Matrix.fromBlocks
      (1 : Matrix k k ℤ) 0 0 M).map C =
      Matrix.fromBlocks ((1 - X : ℤ[X]) • (1 : Matrix k k ℤ[X])) 0 0 (1 - (X : ℤ[X]) • M.map C) := by
    ext (i|i) (j|j)
    · by_cases h : i = j
      · subst h; simp
      · simp [h]
    · simp
    · simp
    · by_cases h : i = j
      · subst h; simp
      · simp [h]
  rw [Matrix.charpolyRev, hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one,
    mul_one, Matrix.charpolyRev]

theorem charpolyRev_reindex {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (σ : m ≃ n) (M : Matrix m m ℤ) : (Matrix.reindex σ σ M).charpolyRev = M.charpolyRev := by
  rw [Matrix.charpolyRev, Matrix.charpolyRev, ← Matrix.det_reindex_self σ (1 - X • M.map C)]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

variable (g : Matrix ι ι ℤ) (r : ℕ)

theorem mem_Fix {x : ι → ℤ} : x ∈ Fix g ↔ Matrix.toLin' g x = x := by
  simp [Fix, LinearMap.mem_ker, sub_eq_zero]

theorem mem_Mov {x : ι → ℤ} : x ∈ Mov g r ↔ Tsum g r x = 0 := LinearMap.mem_ker

theorem Tsum_comm : Tsum g r * Matrix.toLin' g = Matrix.toLin' g * Tsum g r := by
  unfold Tsum
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_succ, ← pow_succ']

theorem toLin'_pow_r (hg : g ^ r = 1) : (Matrix.toLin' g) ^ r = 1 := by
  rw [← Matrix.toLin'_pow, hg, Matrix.toLin'_one]
  rfl

theorem Tsum_mul (hg : g ^ r = 1) : Tsum g r * Matrix.toLin' g = Tsum g r := by
  unfold Tsum
  rw [Finset.sum_mul]
  have h1 : ∑ j ∈ range (r + 1), (Matrix.toLin' g) ^ j =
      ∑ j ∈ range r, (Matrix.toLin' g) ^ (j + 1) + (Matrix.toLin' g) ^ 0 :=
    Finset.sum_range_succ' _ _
  have h2 : ∑ j ∈ range (r + 1), (Matrix.toLin' g) ^ j =
      ∑ j ∈ range r, (Matrix.toLin' g) ^ j + (Matrix.toLin' g) ^ r :=
    Finset.sum_range_succ _ _
  rw [h2, toLin'_pow_r g r hg, pow_zero] at h1
  simp_rw [← pow_succ]
  exact (add_right_cancel h1).symm

theorem Tsum_A (hg : g ^ r = 1) (x : ι → ℤ) : Tsum g r (Matrix.toLin' g x) = Tsum g r x :=
  congrArg (fun f : Module.End ℤ (ι → ℤ) => f x) (Tsum_mul g r hg)

theorem A_Tsum (hg : g ^ r = 1) (x : ι → ℤ) : Matrix.toLin' g (Tsum g r x) = Tsum g r x := by
  have := congrArg (fun f : Module.End ℤ (ι → ℤ) => f x) (Tsum_comm g r)
  simp only [Module.End.mul_apply] at this
  rw [← this, Tsum_A g r hg]

theorem Tsum_mem_Fix (hg : g ^ r = 1) (x : ι → ℤ) : Tsum g r x ∈ Fix g :=
  (mem_Fix g).mpr (A_Tsum g r hg x)

theorem Tsum_fix {x : ι → ℤ} (hx : x ∈ Fix g) : Tsum g r x = (r : ℤ) • x := by
  have hx' := (mem_Fix g).mp hx
  have hpow : ∀ j : ℕ, ((Matrix.toLin' g) ^ j) x = x := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, hx']
  simp only [Tsum, LinearMap.sum_apply, hpow, Finset.sum_const, Finset.card_range]
  rw [Nat.cast_smul_eq_nsmul]

omit [Fintype ι] [DecidableEq ι] in
theorem smul_eq_zero_nat (hr : 0 < r) {x : ι → ℤ} (h : (r : ℤ) • x = 0) : x = 0 := by
  funext i
  have := congr_fun h i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero,
    hr.ne', false_or] at this
  exact this

theorem inter_zero (hr : 0 < r) {x : ι → ℤ} (hF : x ∈ Fix g) (hK : x ∈ Mov g r) : x = 0 := by
  have h1 := Tsum_fix g r hF
  rw [(mem_Mov g r).mp hK] at h1
  exact smul_eq_zero_nat r hr h1.symm

theorem Mov_stable_A (x : ι → ℤ) (hx : x ∈ Mov g r) : Matrix.toLin' g x ∈ Mov g r := by
  rw [mem_Mov] at hx ⊢
  have := congrArg (fun f : Module.End ℤ (ι → ℤ) => f x) (Tsum_comm g r)
  simp only [Module.End.mul_apply] at this
  rw [this, hx, map_zero]

/-- `g` restricted to `K = ker T`. -/
noncomputable def AK : Module.End ℤ (Mov g r) := (Matrix.toLin' g).restrict (Mov_stable_A g r)

theorem AK_pow_coe (n : ℕ) (x : Mov g r) :
    (((AK g r) ^ n) x : ι → ℤ) = ((Matrix.toLin' g) ^ n) (x : ι → ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
    rfl

theorem AK_pow_r (hg : g ^ r = 1) : (AK g r) ^ r = 1 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [AK_pow_coe, toLin'_pow_r g r hg]
  rfl

/-- The sum map `F × K → N`. -/
noncomputable def phi : (Fix g × Mov g r) →ₗ[ℤ] (ι → ℤ) := (Fix g).subtype.coprod (Mov g r).subtype

theorem phi_injective (hr : 0 < r) : Function.Injective (phi g r) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨f, k⟩ h
  have h' : (f : ι → ℤ) + (k : ι → ℤ) = 0 := h
  have hkF : (k : ι → ℤ) ∈ Fix g := by
    have : (k : ι → ℤ) = -(f : ι → ℤ) := eq_neg_of_add_eq_zero_right h'
    rw [this]; exact neg_mem f.2
  have hk0 : (k : ι → ℤ) = 0 := inter_zero g r hr hkF k.2
  have hf0 : (f : ι → ℤ) = 0 := by rw [hk0, add_zero] at h'; exact h'
  ext <;> simp [hf0, hk0]

theorem phi_equivariant :
    Matrix.toLin' g ∘ₗ phi g r = phi g r ∘ₗ (LinearMap.id.prodMap (AK g r)) := by
  apply LinearMap.ext
  rintro ⟨f, k⟩
  show Matrix.toLin' g ((f : ι → ℤ) + (k : ι → ℤ)) = (f : ι → ℤ) + Matrix.toLin' g (k : ι → ℤ)
  rw [map_add, (mem_Fix g).mp f.2]

theorem L_mem (hg : g ^ r = 1) (y : ι → ℤ) :
    ((r : ℤ) • (LinearMap.id : Module.End ℤ (ι → ℤ)) - Tsum g r) y ∈ Mov g r := by
  rw [mem_Mov]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_zsmul]
  rw [Tsum_fix g r (Tsum_mem_Fix g r hg y), sub_self]

/-- The map `N → F × K`, `y ↦ (T y, r y − T y)`. -/
noncomputable def psi (hg : g ^ r = 1) : (ι → ℤ) →ₗ[ℤ] (Fix g × Mov g r) :=
  LinearMap.prod (LinearMap.codRestrict (Fix g) (Tsum g r) (Tsum_mem_Fix g r hg))
    (LinearMap.codRestrict (Mov g r) ((r : ℤ) • (LinearMap.id : Module.End ℤ (ι → ℤ)) - Tsum g r) (L_mem g r hg))

theorem psi_injective (hr : 0 < r) (hg : g ^ r = 1) : Function.Injective (psi g r hg) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  have h1 : Tsum g r y = 0 := by
    simpa [psi] using congrArg (fun p : Fix g × Mov g r => (p.1 : ι → ℤ)) hy
  have h2 : (r : ℤ) • y - Tsum g r y = 0 := by
    simpa [psi] using congrArg (fun p : Fix g × Mov g r => (p.2 : ι → ℤ)) hy
  rw [h1, sub_zero] at h2
  exact smul_eq_zero_nat r hr h2

theorem finrank_add (hr : 0 < r) (hg : g ^ r = 1) :
    Module.finrank ℤ (Fix g) + Module.finrank ℤ (Mov g r) = Fintype.card ι := by
  apply le_antisymm
  · have := LinearMap.finrank_le_finrank_of_injective (phi_injective g r hr)
    rwa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at this
  · have := LinearMap.finrank_le_finrank_of_injective (psi_injective g r hr hg)
    rwa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at this

theorem toMatrix_reindex_self {κ μ M : Type} [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] [AddCommGroup M] [Module ℤ M] (b : Module.Basis κ ℤ M) (σ : κ ≃ μ)
    (f : Module.End ℤ M) :
    LinearMap.toMatrix (b.reindex σ) (b.reindex σ) f =
      Matrix.reindex σ σ (LinearMap.toMatrix b b f) := by
  ext i j
  rw [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, LinearMap.toMatrix_apply]

theorem charpolyRev_eq (hr : 0 < r) (hg : g ^ r = 1) {e k : ℕ} (bF : Module.Basis (Fin e) ℤ (Fix g))
    (bK : Module.Basis (Fin k) ℤ (Mov g r)) :
    g.charpolyRev = (1 - X) ^ e * (LinearMap.toMatrix bK bK (AK g r)).charpolyRev := by
  have he : Module.finrank ℤ (Fix g) = e := by
    rw [Module.finrank_eq_card_basis bF, Fintype.card_fin]
  have hk : Module.finrank ℤ (Mov g r) = k := by
    rw [Module.finrank_eq_card_basis bK, Fintype.card_fin]
  have hcard : Fintype.card (Fin e ⊕ Fin k) = Fintype.card ι := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← he, ← hk, finrank_add g r hr hg]
  obtain ⟨σ⟩ : Nonempty (Fin e ⊕ Fin k ≃ ι) := ⟨Fintype.equivOfCardEq hcard⟩
  have hgP : g * LinearMap.toMatrix ((bF.prod bK).reindex σ) (Pi.basisFun ℤ ι) (phi g r) =
      LinearMap.toMatrix ((bF.prod bK).reindex σ) (Pi.basisFun ℤ ι) (phi g r) *
        LinearMap.toMatrix ((bF.prod bK).reindex σ) ((bF.prod bK).reindex σ)
          (LinearMap.id.prodMap (AK g r)) := by
    have h1 : LinearMap.toMatrix (Pi.basisFun ℤ ι) (Pi.basisFun ℤ ι) (Matrix.toLin' g) = g := by
      rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
    calc g * LinearMap.toMatrix ((bF.prod bK).reindex σ) (Pi.basisFun ℤ ι) (phi g r)
        = LinearMap.toMatrix (Pi.basisFun ℤ ι) (Pi.basisFun ℤ ι) (Matrix.toLin' g) *
            LinearMap.toMatrix ((bF.prod bK).reindex σ) (Pi.basisFun ℤ ι) (phi g r) := by
          rw [h1]
      _ = LinearMap.toMatrix ((bF.prod bK).reindex σ) (Pi.basisFun ℤ ι)
            (Matrix.toLin' g ∘ₗ phi g r) := by rw [← LinearMap.toMatrix_comp]
      _ = LinearMap.toMatrix ((bF.prod bK).reindex σ) (Pi.basisFun ℤ ι)
            (phi g r ∘ₗ (LinearMap.id.prodMap (AK g r))) := by rw [phi_equivariant]
      _ = _ := by rw [← LinearMap.toMatrix_comp]
  have hdet : (LinearMap.toMatrix ((bF.prod bK).reindex σ) (Pi.basisFun ℤ ι) (phi g r)).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hxv : ⇑(((bF.prod bK).reindex σ).repr (((bF.prod bK).reindex σ).equivFun.symm v)) = v := by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    have hm := LinearMap.toMatrix_mulVec_repr ((bF.prod bK).reindex σ) (Pi.basisFun ℤ ι) (phi g r)
      (((bF.prod bK).reindex σ).equivFun.symm v)
    rw [hxv, hv] at hm
    have hφx : phi g r (((bF.prod bK).reindex σ).equivFun.symm v) = 0 := by
      funext i
      have := congr_fun hm i
      simpa using this.symm
    have hx0 : ((bF.prod bK).reindex σ).equivFun.symm v = 0 :=
      phi_injective g r hr (by rw [hφx, map_zero])
    apply hv0
    have hv' : v = ((bF.prod bK).reindex σ).equivFun (((bF.prod bK).reindex σ).equivFun.symm v) :=
      (LinearEquiv.apply_symm_apply _ _).symm
    rw [hv', hx0]
    exact LinearEquiv.map_zero _
  rw [charpolyRev_eq_of_conj _ _ _ hgP hdet, toMatrix_reindex_self, charpolyRev_reindex,
    LinearMap.toMatrix_prodMap, LinearMap.toMatrix_id, charpolyRev_fromBlocks_one,
    Fintype.card_fin]

theorem det_one_sub {k : ℕ} (bK : Module.Basis (Fin k) ℤ (Mov g r)) :
    (1 - LinearMap.toMatrix bK bK (AK g r)).det = detMov g r := by
  have hres : (1 - Matrix.toLin' g).restrict (Mov_stable g r) = 1 - AK g r := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  rw [detMov, hres, ← LinearMap.det_toMatrix bK, map_sub, LinearMap.toMatrix_one]

end D1

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! Module D1 (characteristic polynomial). -/
theorem charpolyRev_factor (g : Matrix ι ι ℤ) (r : ℕ) (hr : 0 < r) (hg : g ^ r = 1) :
    ∃ Q : ℤ[X], g.charpolyRev = (1 - X) ^ Module.finrank ℤ (Fix g) * Q ∧
      Q.eval 1 = detMov g r ∧ 0 < detMov g r := by
  set bF := Module.finBasis ℤ (Fix g)
  set bK := Module.finBasis ℤ (Mov g r)
  set M := LinearMap.toMatrix bK bK (D1.AK g r) with hMdef
  have hQ1 : M.charpolyRev.eval 1 = detMov g r := by
    have hid : M.map (RingHom.id ℤ) = M := by ext i j; rfl
    show Polynomial.eval₂ (RingHom.id ℤ) 1 M.charpolyRev = _
    rw [D1.charpolyRev_eval₂, one_smul, hid]
    exact D1.det_one_sub g r bK
  refine ⟨M.charpolyRev, D1.charpolyRev_eq g r hr hg bF bK, hQ1, ?_⟩
  · have hdetM := D1.det_one_sub g r bK
    rw [← hMdef] at hdetM
    have hMr : M ^ r = 1 := by
      rw [hMdef, LinearMap.toMatrix_pow, D1.AK_pow_r g r hg, LinearMap.toMatrix_one]
    -- `1 - M` is injective, so its determinant is nonzero
    have hne1 : (1 - M).det ≠ 0 := by
      intro h0
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hxv : ⇑(bK.repr (bK.equivFun.symm v)) = v := by
        rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      have hm := LinearMap.toMatrix_mulVec_repr bK bK (1 - D1.AK g r) (bK.equivFun.symm v)
      rw [map_sub, LinearMap.toMatrix_one, ← hMdef, hxv, hv] at hm
      have h1 : bK.repr ((1 - D1.AK g r) (bK.equivFun.symm v)) = 0 := by
        ext i
        simpa using (congr_fun hm i).symm
      rw [LinearEquiv.map_eq_zero_iff] at h1
      have h2 : ((bK.equivFun.symm v : Mov g r) : ι → ℤ) -
          Matrix.toLin' g ((bK.equivFun.symm v : Mov g r) : ι → ℤ) = 0 :=
        congrArg Subtype.val h1
      have hF : ((bK.equivFun.symm v : Mov g r) : ι → ℤ) ∈ Fix g := by
        rw [D1.mem_Fix]; exact (sub_eq_zero.mp h2).symm
      have hx0 : bK.equivFun.symm v = 0 :=
        Subtype.ext (D1.inter_zero g r hr hF (bK.equivFun.symm v).2)
      apply hv0
      rw [← bK.equivFun.apply_symm_apply v, hx0, map_zero]
    have hne : detMov g r ≠ 0 := hdetM ▸ hne1
    -- the real polynomial `q(t) = det(1 - t M)`
    set q : ℝ[X] := M.charpolyRev.map (Int.castRingHom ℝ) with hqdef
    have hq : ∀ c : ℝ, q.eval c = (1 - c • M.map (Int.castRingHom ℝ)).det := fun c => by
      rw [hqdef, Polynomial.eval_map, D1.charpolyRev_eval₂]
    have hq0 : q.eval 0 = 1 := by rw [hq, zero_smul, sub_zero, Matrix.det_one]
    have hq1 : q.eval 1 = (detMov g r : ℝ) := by
      rw [hqdef, Polynomial.eval_map, ← map_one (Int.castRingHom ℝ), Polynomial.eval₂_hom, hQ1]
      simp
    have hqne : ∀ c ∈ Set.Icc (0 : ℝ) 1, q.eval c ≠ 0 := by
      rintro c ⟨hc0, hc1⟩
      rcases hc1.lt_or_eq with hlt | rfl
      · rw [hq]
        intro h0
        have hNr : (c • M.map (Int.castRingHom ℝ)) ^ r = c ^ r • (1 : Matrix (Fin _) (Fin _) ℝ) := by
          rw [_root_.smul_pow, ← RingHom.mapMatrix_apply, ← map_pow, hMr, map_one]
        have hgeom := congrArg Matrix.det (mul_neg_geom_sum (c • M.map (Int.castRingHom ℝ)) r)
        rw [Matrix.det_mul, h0, zero_mul, hNr,
          show (1 : Matrix (Fin _) (Fin _) ℝ) - c ^ r • 1 = (1 - c ^ r) • 1 by
            rw [sub_smul, one_smul], Matrix.det_smul, Matrix.det_one, mul_one] at hgeom
        have hpos : 0 < 1 - c ^ r := sub_pos.mpr (pow_lt_one₀ hc0 hlt hr.ne')
        exact (pow_pos hpos _).ne' hgeom.symm
      · rw [hq1]; exact_mod_cast hne
    by_contra hle
    rw [not_lt] at hle
    have hlt : (detMov g r : ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne hle hne
    have hmem : (0 : ℝ) ∈ Set.Icc (q.eval 1) (q.eval 0) := by
      rw [hq0, hq1]; exact ⟨hlt.le, zero_le_one⟩
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' zero_le_one
      (Polynomial.continuous q).continuousOn hmem
    exact hqne c hc hc0
end Mod_D1_Charpoly

end Stapledon123

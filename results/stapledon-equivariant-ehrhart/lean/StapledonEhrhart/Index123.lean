import StapledonEhrhart.Defs123

/-!
# Conjecture 12.3, proof step: the index chain

|det((1 − g)|_K)| = [TN : rF] · [K : (1 − g)N] (`detMov_natAbs`), and
[F : Λ] · [TN : rF] = r^e · [TN : Λ] for Λ of finite index in TN (`index_identity`). This is the index
chain found by GPT-6.2 Astra (run f010-r1).
-/

namespace Stapledon123

open Finset Matrix Polynomial
open scoped Pointwise
open Stapledon122 (toReal polytope fixedLatticePoints ehrhartSeries phiSeries IsSetup)

section Mod_D2_Index
namespace D2

section Gen
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `T = ∑_{i<r} Gⁱ` for an abstract endomorphism `G`. -/
noncomputable def Ts (G : Module.End ℤ (ι → ℤ)) (r : ℕ) : Module.End ℤ (ι → ℤ) :=
  ∑ i ∈ range r, G ^ i

theorem toLin_pow (g : Matrix ι ι ℤ) (r : ℕ) (hg : g ^ r = 1) : Matrix.toLin' g ^ r = 1 := by
  have h : ∀ k : ℕ, Matrix.toLin' g ^ k = Matrix.toLin' (g ^ k) := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one] <;> rfl
    | succ k ih => rw [pow_succ, ih, pow_succ, Matrix.toLin'_mul] <;> rfl
  rw [h, hg, Matrix.toLin'_one] <;> rfl

variable {G : Module.End ℤ (ι → ℤ)} {r : ℕ}

theorem sum_shift (hG : G ^ r = 1) : (∑ i ∈ range r, G ^ (i + 1)) = Ts G r := by
  have h1 := Finset.sum_range_succ' (fun i => G ^ i) r
  have h2 := Finset.sum_range_succ (fun i => G ^ i) r
  simp only [pow_zero] at h1
  rw [hG] at h2
  unfold Ts
  exact add_right_cancel (h1.symm.trans h2)

theorem Ts_mul (hG : G ^ r = 1) : Ts G r * G = Ts G r := by
  have : Ts G r * G = ∑ i ∈ range r, G ^ (i + 1) := by
    unfold Ts
    rw [Finset.sum_mul]
    simp_rw [← pow_succ]
  rw [this, sum_shift hG]

theorem mul_Ts (hG : G ^ r = 1) : G * Ts G r = Ts G r := by
  have : G * Ts G r = ∑ i ∈ range r, G ^ (i + 1) := by
    unfold Ts
    rw [Finset.mul_sum]
    simp_rw [← pow_succ']
  rw [this, sum_shift hG]

theorem Ts_G_apply (hG : G ^ r = 1) (x : ι → ℤ) : Ts G r (G x) = Ts G r x :=
  congrArg (fun f : Module.End ℤ (ι → ℤ) => f x) (Ts_mul hG)

theorem G_Ts_apply (hG : G ^ r = 1) (x : ι → ℤ) : G (Ts G r x) = Ts G r x :=
  congrArg (fun f : Module.End ℤ (ι → ℤ) => f x) (mul_Ts hG)

theorem Ts_apply (x : ι → ℤ) : Ts G r x = ∑ i ∈ range r, (G ^ i) x := by
  unfold Ts
  rw [LinearMap.sum_apply]

theorem pow_apply_of_fixed {x : ι → ℤ} (hx : G x = x) (i : ℕ) : (G ^ i) x = x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ']
    show G ((G ^ i) x) = x
    rw [ih, hx]

theorem Ts_fixed {x : ι → ℤ} (hx : G x = x) : Ts G r x = r • x := by
  rw [Ts_apply]
  simp [pow_apply_of_fixed hx]

theorem mem_kerG1 {x : ι → ℤ} : x ∈ LinearMap.ker (G - 1) ↔ G x = x := by
  simp [sub_eq_zero]

theorem nsmul_eq_zero_lat (hr : 0 < r) {x : ι → ℤ} (hx : r • x = 0) : x = 0 := by
  funext i
  have := congrFun hx i
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] at this
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd (by exact_mod_cast h0 : r = 0) (Nat.pos_iff_ne_zero.mp hr)
  · exact h0

theorem one_sub_mem (hG : G ^ r = 1) (x : ι → ℤ) : (1 - G) x ∈ LinearMap.ker (Ts G r) := by
  rw [LinearMap.mem_ker]
  simp [map_sub, Ts_G_apply hG]

/-- For an endomorphism `φ` stable and injective on `P`: `[P : φ P] = |det(φ|_P)|`. -/
theorem relIndex_map_eq_det (P : Submodule ℤ (ι → ℤ)) (φ : Module.End ℤ (ι → ℤ))
    (hst : ∀ x ∈ P, φ x ∈ P) (hinj : Function.Injective (φ.restrict hst)) :
    (P.map φ).toAddSubgroup.relIndex P.toAddSubgroup =
      (LinearMap.det (φ.restrict hst)).natAbs := by
  set f := φ.restrict hst with hf
  let e : P ≃ₗ[ℤ] LinearMap.range f := LinearEquiv.ofInjective f hinj
  have key : (LinearMap.det f).natAbs = Nat.card (P ⧸ LinearMap.range f) := by
    rw [← Submodule.natAbs_det_equiv (LinearMap.range f) e]
    congr 2
  rw [key]
  have hrange : (P.subtype.toAddMonoidHom).range = P.toAddSubgroup := by
    ext x
    simp
  have hidx : (P.map φ).toAddSubgroup.relIndex P.toAddSubgroup =
      ((P.map φ).toAddSubgroup.comap P.subtype.toAddMonoidHom).index := by
    rw [AddSubgroup.index_comap, hrange]
  rw [hidx]
  have hsub : (P.map φ).toAddSubgroup.comap P.subtype.toAddMonoidHom =
      (LinearMap.range f).toAddSubgroup := by
    ext ⟨x, hx⟩
    simp only [AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, Submodule.mem_map,
      LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype, LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy, hyx⟩
      refine ⟨⟨y, hy⟩, ?_⟩
      apply Subtype.ext
      simp [hf, LinearMap.restrict_apply, ← hyx]
    · rintro ⟨⟨y, hy⟩, hyx⟩
      refine ⟨y, hy, ?_⟩
      have := congrArg Subtype.val hyx
      simpa [hf, LinearMap.restrict_apply] using this
  rw [hsub]
  rfl

theorem inj_one_sub (hr : 0 < r)
    (hst : ∀ x ∈ LinearMap.ker (Ts G r), (1 - G) x ∈ LinearMap.ker (Ts G r)) :
    Function.Injective ((1 - G).restrict hst) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hx' : (1 - G) (x : ι → ℤ) = 0 := by
    have := congrArg Subtype.val hx
    simpa [LinearMap.restrict_apply] using this
  have hfix : G (x : ι → ℤ) = x := by
    have : (x : ι → ℤ) - G x = 0 := by simpa using hx'
    exact (sub_eq_zero.mp this).symm
  have hT : Ts G r (x : ι → ℤ) = 0 := LinearMap.mem_ker.mp x.2
  rw [Ts_fixed hfix] at hT
  exact Subtype.ext (nsmul_eq_zero_lat hr hT)

/-- `[P : r P] = r ^ rank P` for every sublattice `P`. -/
theorem index_smul (hr : 0 < r) (P : Submodule ℤ (ι → ℤ)) :
    (P.map ((r : ℤ) • (1 : Module.End ℤ (ι → ℤ)))).toAddSubgroup.relIndex P.toAddSubgroup =
      r ^ Module.finrank ℤ P := by
  have hst : ∀ x ∈ P, ((r : ℤ) • (1 : Module.End ℤ (ι → ℤ))) x ∈ P := fun x hx =>
    P.smul_mem (r : ℤ) hx
  have hrestr : ((r : ℤ) • (1 : Module.End ℤ (ι → ℤ))).restrict hst =
      (r : ℤ) • (LinearMap.id : P →ₗ[ℤ] P) := by
    rfl
  have hinj : Function.Injective (((r : ℤ) • (1 : Module.End ℤ (ι → ℤ))).restrict hst) := by
    intro x y hxy
    apply Subtype.ext
    funext i
    have h1 := congrFun (congrArg Subtype.val hxy) i
    have h' : (r : ℤ) * (x : ι → ℤ) i = (r : ℤ) * (y : ι → ℤ) i := h1
    exact mul_left_cancel₀ (by exact_mod_cast hr.ne') h'
  rw [relIndex_map_eq_det P _ hst hinj, hrestr, LinearMap.det_smul, LinearMap.det_id, mul_one,
    Int.natAbs_pow]
  simp

theorem map_smul_eq_map_Ts :
    (LinearMap.ker (G - 1)).map ((r : ℤ) • (1 : Module.End ℤ (ι → ℤ))) =
      (LinearMap.ker (G - 1)).map (Ts G r) := by
  ext x
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    rw [Ts_fixed (mem_kerG1.mp hy)]
    simp
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    rw [Ts_fixed (mem_kerG1.mp hy)]
    simp

theorem top_toAS : (⊤ : Submodule ℤ (ι → ℤ)).toAddSubgroup = ⊤ := by
  ext x
  simp

theorem ker_Ts_coe :
    ((Ts G r : Module.End ℤ (ι → ℤ)) : (ι → ℤ) →+ (ι → ℤ)).ker =
      (LinearMap.ker (Ts G r)).toAddSubgroup := by
  ext x
  rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, LinearMap.mem_ker]
  rfl

theorem ker_one_sub_coe :
    ((1 - G : Module.End ℤ (ι → ℤ)) : (ι → ℤ) →+ (ι → ℤ)).ker =
      (LinearMap.ker (G - 1)).toAddSubgroup := by
  ext x
  rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, LinearMap.mem_ker]
  change x - G x = 0 ↔ G x - x = 0
  rw [sub_eq_zero, sub_eq_zero]
  exact eq_comm

/-- `[T N : r F] = [N : F + K]`. -/
theorem idxA_gen :
    ((LinearMap.ker (G - 1)).map ((r : ℤ) • (1 : Module.End ℤ (ι → ℤ)))).toAddSubgroup.relIndex
        (LinearMap.range (Ts G r)).toAddSubgroup =
      ((LinearMap.ker (G - 1)).toAddSubgroup ⊔ (LinearMap.ker (Ts G r)).toAddSubgroup).index := by
  rw [map_smul_eq_map_Ts, LinearMap.range_eq_map, Submodule.map_toAddSubgroup,
    Submodule.map_toAddSubgroup, AddSubgroup.relIndex_map_map, ker_Ts_coe, top_toAS, top_sup_eq,
    AddSubgroup.relIndex_top_right]

theorem detMov_gen (hr : 0 < r) (hG : G ^ r = 1)
    (hst : ∀ x ∈ LinearMap.ker (Ts G r), (1 - G) x ∈ LinearMap.ker (Ts G r)) :
    (LinearMap.det ((1 - G).restrict hst)).natAbs =
      ((LinearMap.ker (G - 1)).map ((r : ℤ) • (1 : Module.End ℤ (ι → ℤ)))).toAddSubgroup.relIndex
          (LinearMap.range (Ts G r)).toAddSubgroup *
        (LinearMap.range (1 - G)).toAddSubgroup.relIndex
          (LinearMap.ker (Ts G r)).toAddSubgroup := by
  have hD := relIndex_map_eq_det (LinearMap.ker (Ts G r)) (1 - G) hst (inj_one_sub hr hst)
  have hle1 : ((LinearMap.ker (Ts G r)).map (1 - G)).toAddSubgroup ≤
      (LinearMap.range (1 - G)).toAddSubgroup :=
    fun _ hx => LinearMap.map_le_range hx
  have hle2 : (LinearMap.range (1 - G)).toAddSubgroup ≤
      (LinearMap.ker (Ts G r)).toAddSubgroup := by
    rintro _ ⟨x, rfl⟩
    exact one_sub_mem hG x
  have hmul := AddSubgroup.relIndex_mul_relIndex _ _ _ hle1 hle2
  have h1 : ((LinearMap.ker (Ts G r)).map (1 - G)).toAddSubgroup.relIndex
      (LinearMap.range (1 - G)).toAddSubgroup =
      ((LinearMap.ker (G - 1)).toAddSubgroup ⊔ (LinearMap.ker (Ts G r)).toAddSubgroup).index := by
    rw [LinearMap.range_eq_map, Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup,
      AddSubgroup.relIndex_map_map, ker_one_sub_coe, top_toAS, top_sup_eq,
      AddSubgroup.relIndex_top_right, sup_comm]
  rw [← hD, ← hmul, h1, idxA_gen]

theorem index_identity_gen (hr : 0 < r) (hG : G ^ r = 1) (Λ : Submodule ℤ (ι → ℤ))
    (hΛ : Λ ≤ LinearMap.range (Ts G r)) :
    Λ.toAddSubgroup.relIndex (LinearMap.ker (G - 1)).toAddSubgroup *
        ((LinearMap.ker (G - 1)).map ((r : ℤ) • (1 : Module.End ℤ (ι → ℤ)))).toAddSubgroup.relIndex
          (LinearMap.range (Ts G r)).toAddSubgroup =
      r ^ Module.finrank ℤ (LinearMap.ker (G - 1)) *
        Λ.toAddSubgroup.relIndex (LinearMap.range (Ts G r)).toAddSubgroup := by
  have hAT : ((LinearMap.ker (G - 1)).map ((r : ℤ) • (1 : Module.End ℤ (ι → ℤ)))).toAddSubgroup ≤
      (LinearMap.range (Ts G r)).toAddSubgroup := by
    rw [map_smul_eq_map_Ts]
    exact fun _ hx => LinearMap.map_le_range hx
  have hTF : (LinearMap.range (Ts G r)).toAddSubgroup ≤ (LinearMap.ker (G - 1)).toAddSubgroup := by
    rintro _ ⟨x, rfl⟩
    exact mem_kerG1.mpr (G_Ts_apply hG x)
  have h1 := AddSubgroup.relIndex_mul_relIndex _ _ _ (show Λ.toAddSubgroup ≤ (LinearMap.range (Ts G r)).toAddSubgroup from
    fun _ hx => hΛ hx) hTF
  have h2 := AddSubgroup.relIndex_mul_relIndex _ _ _ hAT hTF
  have h3 := index_smul hr (LinearMap.ker (G - 1))
  rw [← h1, ← h3, ← h2]
  ring

end Gen

end D2

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem detMov_natAbs (g : Matrix ι ι ℤ) (r : ℕ) (hr : 0 < r) (hg : g ^ r = 1) :
    (detMov g r).natAbs = idxA g r * idxB g r :=
  D2.detMov_gen hr (D2.toLin_pow g r hg) (Mov_stable g r)

theorem index_identity (g : Matrix ι ι ℤ) (r : ℕ) (hr : 0 < r) (hg : g ^ r = 1)
    (Λ : Submodule ℤ (ι → ℤ)) (hΛ : Λ ≤ LinearMap.range (Tsum g r)) :
    Λ.toAddSubgroup.relIndex (Fix g).toAddSubgroup * idxA g r =
      r ^ Module.finrank ℤ (Fix g) *
        Λ.toAddSubgroup.relIndex (LinearMap.range (Tsum g r)).toAddSubgroup :=
  D2.index_identity_gen hr (D2.toLin_pow g r hg) Λ hΛ
end Mod_D2_Index

end Stapledon123

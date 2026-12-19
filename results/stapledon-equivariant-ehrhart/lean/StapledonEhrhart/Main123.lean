import StapledonEhrhart.Statement123
import StapledonEhrhart.Geometry123
import StapledonEhrhart.Partition123
import StapledonEhrhart.ConeSeries123
import StapledonEhrhart.Box123
import StapledonEhrhart.Charpoly123
import StapledonEhrhart.Index123

/-!
# Stapledon's Conjecture 12.3 holds

`conjecture123 : Conjecture123`. For g of order r, with T = Σ_{j<r} gʲ, F = N^g of rank e and
K = ker T, and q = (1 + t + ⋯ + t^(r−1))^e:
φ[t](g) · q = (Σ_m χ_mP(g) t^m)(1 − t^r)^e · Q = R · Q, a polynomial, so φ[t](g) has a value at 1,
namely R(1) Q(1) / r^e = [K : (1 − g)N] · Σ_{|S| = e} [TN : Λ_S], a natural number. Only the
existence of a natural number is exported; the explicit value is built inside the proof.
-/

namespace Stapledon123

open Finset Matrix Polynomial
open scoped Pointwise
open Stapledon122 (toReal polytope fixedLatticePoints ehrhartSeries phiSeries IsSetup)

section Mod_Main
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Main

/-- `A · Σ_{j<r} Aʲ = Σ_{j<r} Aʲ` when `A^r = 1`. -/
lemma mat_shift {A : Matrix ι ι ℤ} {r : ℕ} (hA : A ^ r = 1) :
    A * (∑ j ∈ range r, A ^ j) = ∑ j ∈ range r, A ^ j := by
  rw [Finset.mul_sum]
  simp_rw [← pow_succ']
  have h1 := Finset.sum_range_succ' (fun i => A ^ i) r
  have h2 := Finset.sum_range_succ (fun i => A ^ i) r
  simp only [pow_zero] at h1
  rw [hA] at h2
  exact add_right_cancel (h1.symm.trans h2)

lemma toReal_mulVec (A : Matrix ι ι ℤ) (v : ι → ℤ) :
    toReal (A *ᵥ v) = (A.map (Int.cast : ℤ → ℝ)) *ᵥ toReal v := by
  funext i
  simp only [toReal, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]

lemma toReal_injective : Function.Injective (toReal : (ι → ℤ) → (ι → ℝ)) := by
  intro x y h
  funext i
  have := congrFun h i
  simp only [toReal] at this
  exact_mod_cast this

lemma mem_Fix_iff (A : Matrix ι ι ℤ) (x : ι → ℤ) : x ∈ Fix A ↔ A *ᵥ x = x := by
  simp only [Fix, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply,
    one_apply_eq_self, sub_eq_zero]

lemma Tsum_apply (A : Matrix ι ι ℤ) (r : ℕ) (v : ι → ℤ) :
    Tsum A r v = (∑ j ∈ range r, A ^ j) *ᵥ v := by
  unfold Tsum
  rw [LinearMap.sum_apply, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.toLin'_pow, Matrix.toLin'_apply]

end Main

open Main in
theorem conjecture123 : Conjecture123 := by
  intro H _ _ ι _ _ ρ ℓ V hS g
  by_cases hV : V.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hV
    subst hV
    have h0 : ehrhartSeries ρ (∅ : Finset (ι → ℤ)) g = 0 := by
      ext m
      simp [ehrhartSeries, fixedLatticePoints, polytope]
    refine ⟨0, 0, 1, by simp, ?_, by simp⟩
    simp [phiSeries, h0]
  set r := orderOf g with hr_def
  have hr : 0 < r := orderOf_pos g
  set A := ρ g with hA_def
  have hA : A ^ r = 1 := by rw [hA_def, ← map_pow, pow_orderOf_eq_one, map_one]
  set w := gens ρ V g with hw_def
  have hw : ∀ i, ℓ ⬝ᵥ w i = (r : ℤ) := gens_height ρ ℓ V hS g
  obtain ⟨G, hGind, hpart⟩ :=
    cone_partition w ℓ (fun i => by rw [hw]; exact_mod_cast hr)
  set e := Module.finrank ℤ (Fix A) with he_def
  have hwF : ∀ i, w i ∈ Fix A := by
    intro i
    rw [mem_Fix_iff, hw_def, gens, Matrix.mulVec_mulVec, ← hA_def, mat_shift hA]
  have hwT : ∀ i, w i ∈ LinearMap.range (Tsum A r) := by
    intro i
    exact ⟨_, by rw [Tsum_apply]; rfl⟩
  have he : ∀ S ∈ G, S.card ≤ e := fun S hS' =>
    card_le_finrank w S (hGind S hS') (Fix A) (fun i _ => hwF i)
  obtain ⟨R, hR, hR1⟩ := coneSeries_mul w ℓ r hr hw G hGind hpart e he
  obtain ⟨Q, hQ, hQ1, hpos⟩ := charpolyRev_factor A r hr hA
  have hdet := detMov_natAbs A r hr hA
  have hser : ehrhartSeries ρ V g = PowerSeries.mk (fun m => ((coneSlice w ℓ m).ncard : ℤ)) := by
    unfold ehrhartSeries
    congr 1
    funext m
    rw [fixedLatticePoints_eq_coneSlice ρ ℓ V hS hV g m]
  -- the box counts
  have hsat : ∀ S : Finset (Fin V.card), ∀ x : ι → ℤ,
      toReal x ∈ Submodule.span ℝ (Set.range (fun i : S => toReal (w i))) → x ∈ Fix A := by
    intro S x hx
    let AR : Module.End ℝ (ι → ℝ) := Matrix.toLin' (A.map (Int.cast : ℤ → ℝ))
    have hle : Submodule.span ℝ (Set.range (fun i : S => toReal (w i))) ≤
        LinearMap.ker (AR - 1) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have h1 := (mem_Fix_iff A (w i)).mp (hwF i)
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self,
        sub_eq_zero, AR, Matrix.toLin'_apply]
      rw [← toReal_mulVec, h1]
    have h2 := hle hx
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero, AR,
      Matrix.toLin'_apply] at h2
    rw [← toReal_mulVec] at h2
    exact (mem_Fix_iff A x).mpr (toReal_injective h2)
  set Λ : Finset (Fin V.card) → Submodule ℤ (ι → ℤ) :=
    fun S => Submodule.span ℤ (w '' (S : Set (Fin V.card))) with hΛ_def
  have hΛT : ∀ S, Λ S ≤ LinearMap.range (Tsum A r) := by
    intro S
    rw [hΛ_def, Submodule.span_le]
    rintro _ ⟨i, _, rfl⟩
    exact hwT i
  have hbox : ∀ S ∈ G.filter (fun S => S.card = e),
      ((boxSet w S).ncard : ℤ) * (idxA A r : ℤ) =
        (r : ℤ) ^ e * ((Λ S).toAddSubgroup.relIndex (LinearMap.range (Tsum A r)).toAddSubgroup : ℤ) := by
    intro S hS'
    rw [Finset.mem_filter] at hS'
    rw [boxSet_ncard w S (hGind S hS'.1) (Fix A) (fun i _ => hwF i) hS'.2 (hsat S)]
    have h := index_identity A r hr hA (Λ S) (hΛT S)
    rw [← he_def] at h
    rw [← Nat.cast_mul, ← Nat.cast_pow, ← Nat.cast_mul]
    exact congrArg Nat.cast h
  set n : ℕ := idxB A r * ∑ S ∈ G.filter (fun S => S.card = e),
    (Λ S).toAddSubgroup.relIndex (LinearMap.range (Tsum A r)).toAddSubgroup with hn_def
  have hq1 : ((∑ j ∈ range r, (X : ℤ[X]) ^ j) ^ e).eval 1 = (r : ℤ) ^ e := by
    simp [Polynomial.eval_finsetSum]
  have hgeom : (1 - (X : ℤ[X])) * ∑ j ∈ range r, (X : ℤ[X]) ^ j = 1 - X ^ r :=
    mul_neg_geom_sum X r
  refine ⟨n, R * Q, (∑ j ∈ range r, (X : ℤ[X]) ^ j) ^ e, ?_, ?_, ?_⟩
  · rw [hq1]; exact pow_ne_zero _ (by exact_mod_cast hr.ne')
  · have hpoly : A.charpolyRev * (∑ j ∈ range r, (X : ℤ[X]) ^ j) ^ e = (1 - X ^ r) ^ e * Q := by
      rw [hQ, ← hgeom, mul_pow]; ring
    rw [phiSeries, hser, mul_assoc, ← Polynomial.coe_mul, ← hA_def, hpoly, Polynomial.coe_mul,
      ← mul_assoc, hR, Polynomial.coe_mul]
  · have hQpos : Q.eval 1 = (idxA A r : ℤ) * (idxB A r : ℤ) := by
      rw [hQ1, ← Int.natAbs_of_nonneg hpos.le, hdet]; push_cast; ring
    rw [Polynomial.eval_mul, hR1, hQpos, hq1]
    have key : (∑ S ∈ G.filter (fun S => S.card = e), ((boxSet w S).ncard : ℤ)) *
        ((idxA A r : ℤ) * (idxB A r : ℤ)) = (n : ℤ) * (r : ℤ) ^ e := by
      rw [hn_def]
      push_cast
      rw [← mul_assoc, Finset.sum_mul, Finset.sum_congr rfl hbox, ← Finset.mul_sum]
      ring
    exact_mod_cast key

end Mod_Main

end Stapledon123

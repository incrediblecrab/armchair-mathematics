import StapledonEhrhart.Main
import StapledonEhrhart.Main124
import StapledonEhrhart.Main15
import StapledonEhrhart.Main123

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. The statement is in
`StapledonEhrhart/Statement.lean`; the refutation is `Stapledon122.not_conjecture122`. Conjecture 12.4 in
the fixed-interior-point case is stated in `StapledonEhrhart/Statement124.lean`; its refutation is
`Stapledon124.not_conjecture124Fixed`. Clarke and Kölbl's Conjecture 1.5 in the same case is stated
in `StapledonEhrhart/Statement15.lean`; its refutation is `Stapledon15.not_conjecture15Fixed`.
Conjecture 12.3 is stated in `StapledonEhrhart/Statement123.lean`; its proof is
`Stapledon123.conjecture123`.
-/

section AxiomAudit

open Lean Elab Command in
/-- Fails unless `id` depends only on `propext`, `Classical.choice` and `Quot.sound`. -/
elab "#assert_standard_axioms " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverload id
  let axs ← liftCoreM <| collectAxioms n
  for a in axs do
    unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
      throwError "{n} depends on {a}, which is not one of propext, Classical.choice, Quot.sound"
  logInfo m!"{n} depends on: {axs.toList}"

end AxiomAudit

#assert_standard_axioms Stapledon122.fixed_iff
#assert_standard_axioms Stapledon122.stab_sign_sum_nonneg
#assert_standard_axioms Stapledon122.sign_sum_nonneg
#assert_standard_axioms Stapledon122.sign_sum_nonneg_of_isPermutationCharacter
#assert_standard_axioms Stapledon122.phi1_sign_sum
#assert_standard_axioms Stapledon122.not_isPermutationCharacter_phi1
#assert_standard_axioms Stapledon122.isSetup
#assert_standard_axioms Stapledon122.mem_iff
#assert_standard_axioms Stapledon122.phi_conj
#assert_standard_axioms Stapledon122.ehrhart_of_params
#assert_standard_axioms Stapledon122.phiSeries_rep
#assert_standard_axioms Stapledon122.phi_eq
#assert_standard_axioms Stapledon122.effective
#assert_standard_axioms Stapledon122.phi_sum
#assert_standard_axioms Stapledon122.not_conjecture122

-- Conjecture 12.4 in the fixed-interior-point case (`StapledonEhrhart/Statement124.lean`)
#assert_standard_axioms Stapledon124.isSetup
#assert_standard_axioms Stapledon124.mem_iff
#assert_standard_axioms Stapledon124.z0_interior
#assert_standard_axioms Stapledon124.ehrhart_one
#assert_standard_axioms Stapledon124.ehrhart_σ
#assert_standard_axioms Stapledon124.cube_series
#assert_standard_axioms Stapledon124.sq_series
#assert_standard_axioms Stapledon124.phi_one
#assert_standard_axioms Stapledon124.phi_σ
#assert_standard_axioms Stapledon124.HQ_wW
#assert_standard_axioms Stapledon124.phi_eq
#assert_standard_axioms Stapledon124.trivialMult_ten
#assert_standard_axioms Stapledon124.phi_ten_isCharacter
#assert_standard_axioms Stapledon124.not_conjecture124Fixed
#assert_standard_axioms Stapledon124.not_conjecture124

-- Clarke and Kölbl's Conjecture 1.5 in the fixed-interior-point case (`StapledonEhrhart/Statement15.lean`)
#assert_standard_axioms Stapledon15.HQ_wF
#assert_standard_axioms Stapledon15.phi_eq
#assert_standard_axioms Stapledon15.isCharacter_C2
#assert_standard_axioms Stapledon15.effective
#assert_standard_axioms Stapledon15.trivialMult_ten
#assert_standard_axioms Stapledon15.ρW_injective
#assert_standard_axioms Stapledon15.ℓW_fixed
#assert_standard_axioms Stapledon124.Conjecture124Fixed.to15
#assert_standard_axioms Stapledon15.not_conjecture15Fixed
#assert_standard_axioms Stapledon15.not_conjecture15

-- Conjecture 12.3 (`StapledonEhrhart/Statement123.lean`)
#assert_standard_axioms Stapledon123.HasValueAt1.unique
#assert_standard_axioms Stapledon123.gens_height
#assert_standard_axioms Stapledon123.fixedLatticePoints_eq_coneSlice
#assert_standard_axioms Stapledon123.cone_partition
#assert_standard_axioms Stapledon123.coneSeries_mul
#assert_standard_axioms Stapledon123.card_le_finrank
#assert_standard_axioms Stapledon123.boxSet_ncard
#assert_standard_axioms Stapledon123.charpolyRev_factor
#assert_standard_axioms Stapledon123.detMov_natAbs
#assert_standard_axioms Stapledon123.index_identity
#assert_standard_axioms Stapledon123.conjecture123

```lean
namespace BallFiveReplay

def trial (x : BitVec 81) : BitVec 1 :=
  let a := (0#1) ++ (x.extractLsb' 3 5)
  let b := (0#1) ++ (x.extractLsb' 17 5)
  ((a-b).extractLsb' 5 1) &&& ((b-a).extractLsb' 5 1)

theorem discover (x : BitVec 81) : trial x ≠ 1#1 := by
  unfold trial
  bv_decide (config := { binaryProofs := false, embeddedConstraintSubst := false,
    andFlattening := false })

open Std.Tactic.BVDecide

#check BVLogicalExpr.Unsat
#check BVLogicalExpr.eval
#check BVLogicalExpr.sat_and
#check BVExpr.Assignment
#check BVExpr.eval
#check Reflect.verifyBVExpr

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem checked : discover._expr_def_1_1.Unsat :=
  Reflect.unsat_of_verifyBVExpr_eq_true _ discover._cert_def_1_1 (by rfl)

theorem trial_kernel (x : BitVec 81) : trial x ≠ 1#1 := by
  intro h
  have hh := checked (Lean.RArray.leaf { w := 81, bv := x })
  first
  | exact Bool.noConfusion ((show discover._expr_def_1_1.eval
        (Lean.RArray.leaf { w := 81, bv := x }) = true from by
          change (trial x == 1#1) = true
          simp [h]).symm.trans hh)
  | unfold trial at h
    bv_normalize at h
    trace_state
    apply Bool.noConfusion (v := False) (?_ : true = false)
    refine Eq.trans ?_ hh
    symm
    first | assumption | trace_state; rfl

end BallFiveReplay
```

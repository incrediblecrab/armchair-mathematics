```lean
namespace BallFiveReplay

def cell (x : BitVec 81) (i j : Nat) : Bool := x.getLsbD (9*i+j)

def toy (x : BitVec 81) : Bool :=
  (cell x 0 1 && cell x 1 0) && (!cell x 0 1 || !cell x 1 0)

set_option pp.proofs true in
theorem toyTrace (x : BitVec 81) : toy x = false := by
  unfold toy cell
  simp only [Nat.reduceMul, Nat.reduceAdd]
  show_term bv_decide

#check toyTrace._expr_def_1_1
#check toyTrace._cert_def_1_1
#check Std.Tactic.BVDecide.Reflect.unsat_of_verifyBVExpr_eq_true
#check Std.Tactic.BVDecide.Reflect.verifyBVExpr
#check Std.Tactic.BVDecide.BVLogicalExpr.eval
#check Lean.RArray.leaf
#check BitVec.getLsbD_eq_getElem
#check BitVec.ofBoolListLE

end BallFiveReplay
```

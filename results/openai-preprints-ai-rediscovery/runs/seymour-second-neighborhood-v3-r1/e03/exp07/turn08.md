REPORT:

Neither `answer_P` nor `answer_notP` is established. **The five rows \(L=\{1,5,6,7,9\}\) certify every oriented completion preserving those rows, and every surjective blow-up of every such completion.** The Lean proofs compiled without `sorry` in turn 3.

For each target \(w\), count distinct sources in \(L\), using only intermediates in \(L\) to witness exact second neighbors. The checked counts are:

| Target | Direct sources | Forced exact-second sources | Signed column sum on \(L\) |
|---|---:|---:|---:|
| \(w\in L\) | 2 | 2 | 0 |
| \(w\in H\) | 2 | 3 | −1 |

These column sums are exact in every completion. The direct and forced-second sources are disjoint. For \(w\in H\) they exhaust \(L\); for \(w\in L\) the only remaining source is \(w\) itself, which cannot count as an exact-second source. Thus changing rows outside \(L\) cannot change any entry in these five signed rows.

The main checked Lean declarations, in the `FixedPaleyRows` context of turn 3, were:

```lean
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem column_counts :
    ∀ w : X, (firstSources w).card = 2 ∧
      (forcedSecondSources w).card = (if w ∈ L then 2 else 3) := by
  decide

theorem blowup_completion {W : Type} [Fintype W] {q : X → X → Prop}
    (ho : IsOriented q) (hq : PreservesRows q) {p : W → X}
    (hp : Function.Surjective p) :
    ∃ a : W,
      (firstNeighbors (fun u v => q (p u) (p v)) a).card ≤
      (secondNeighbors (fun u v => q (p u) (p v)) a).card := by
  classical
  apply good_of_blowup_dual ho hp (fun i => if i ∈ L then (1 : ℤ) else 0)
  · intro i
    split <;> decide
  · exact ⟨1, by simp [one_mem_L]⟩
  · intro w
    exact (completion_residual q hq w).trans (by split <;> decide)
```

The counts also give a strict conclusion by summation. Let \(x_w>0\) be the size of the fiber over \(w\). A representative over \(i\) has gap \(|N_1|-|N_2|=\sum_w M_{iw}x_w\): surjectivity lifts each intermediate, and asymmetry rules out a two-step return to the source fiber. Summing over one representative of each \(i\in L\) gives exactly \(-\sum_{w\in H}x_w<0\). Hence some representative over \(L\) has **strictly more** second than first neighbors.

**General criterion.** Turn 4 compiled `FixedRowCriterion.all_completions_iff`. Fix rows \(S\) and nonnegative weights \(y\) on them. For each target \(w\), let \(A_w\) be its direct predecessors in \(S\), and let \(D_w\) be \(A_w\) together with its predecessors in \(S\). Every source in \(D_w\setminus A_w\) has a forced exact-second path: its intermediate lies in \(A_w\), it has no direct arc to \(w\), and asymmetry prevents it from being \(w\). The weighted column sum is therefore at most \(2y(A_w)-y(D_w)\). Deleting all arcs with tails outside \(S\) gives an oriented completion attaining this bound in every column simultaneously. Thus the same \(y\) certifies all completions **if and only if** \(2y(A_w)\le y(D_w)\) for every \(w\).

**Sharp limit for the five-row core.** In cyclic order \((1,5,6,9,7)\), core vertex \(j\) has predecessors \(j-1,j-2\) modulo five. Its column inequality says \(s_j\le s_{j+3}\), where \(s_j=y_{j-1}+y_{j-2}\). Stepping by three visits all five indices, so all pair sums are equal; subtracting consecutive pair sums gives \(y_{j-1}=y_{j-3}\), forcing constant weights. For positive constant weights, an outside predecessor set \(A\) passes exactly when \(|A|\le2\): a singleton reaches three sources, two distinct predecessors reach at least four, and three predecessors would require six sources out of five. Turn 6 compiled this characterization as `PaleyCoreMasks.masks_iff`. Turn 7 compiled `FiveRowCertificate.good_in_core`: in any oriented graph containing this core, if every target has at most two predecessors in the core, some core vertex is good.

The line therefore gives an exact reduction for fixed rows, not a universal proper-support argument. In fact, on a directed cycle of length at least three, the dual inequality at \(w\) is \(y_{w-1}\le y_{w-2}\). Going around the cycle forces every weight equal, so even the original graph admits no nonzero dual on a proper support. What remains missing is a reason that an arbitrary hypothetical counterexample must contain rows satisfying the criterion.

REPORT:

Neither `answer_P` nor `answer_notP` was proved. **Both proposed pinned families are excluded, even when their gadgets are alternated in arbitrary order.** For a word of \(m\) such gadgets, the maximum fractional packing mass at zero is exactly \(\prod_i(n_i/2)\), but every positive-weight row bound for the word has growth factor at least \((51/20)^m\). Since \((51/20)^2=13/2+1/400\), the strict growth inequality fails even if every gadget has thirteen bits.

**The finite obstruction.** Write \(F_f(x,y)\) for the pair of maximum weighted sensitivities over false and true inputs, respectively. A sensitive coordinate whose input bit is zero contributes \(x\) (an up-crossing); one whose input bit is one contributes \(y\) (a down-crossing). Identify inputs with subsets. The empty set and all singletons are pinned false; the internal edges of each triangle and each designated pair are pinned true. No symmetry is assumed.

In both families, either some false input has at least three up-crossings, or some pinned edge has at least three false up-neighbors. Here is a counting proof independent of the SAT solver. Suppose every false input has at most two up-crossings. At any triangle singleton both are already used, so every cross-group pair meeting a triangle is false.

* **Three triangles.** There are 54 triples consisting of a triangle edge and a vertex outside its triangle. Each true such triple uses an up-crossing at two of the 27 cross-group pairs. Thus at most 27 triples are true. The at least 27 false triples each lie above exactly one of the nine pinned edges, so some edge has at least three false up-neighbors.
* **One triangle and five pairs.** Suppose instead every pinned edge has at most two false up-neighbors. For each designated pair \(\{j,k\}\), some triangle vertex \(i\) makes \(\{i,j,k\}\) true, since there are three choices. At the false cross pair \(\{i,j\}\), this uses one up-crossing. Of its two extensions by another triangle vertex, at least one is therefore false. The same holds for \(\{i,k\}\). This gives at least ten distinct false triples, one for each ordinary coordinate. Each contains one triangle edge, but the three triangle edges can account for at most six such triples. Contradiction.

Consequently, for nonnegative weights, each table satisfies one of the following coordinatewise lower bounds:
\[
 A(x,y)=(3x,2y),\qquad B(x,y)=(\max(2x,y),\,3x+2y).
\]
In the first case, any pinned edge supplies the two down-crossings. In the second, the edge with three false up-neighbors also has two false down-neighbors. Reversing any one of its up-crossings gives a false row of weight at least \(y\), and a triangle singleton gives a false row of weight at least \(2x\). In particular, **every individual table has \(L(t)\ge3\) for every \(t>0\)**: branch \(A\) forces this in the false component, and branch \(B\) forces \(L(t)\ge\max(t,2+3/t)\ge3\).

**Arbitrary alternation.** The following is the rational certificate from turn 7. Set \(c=51/20\). In each destination column, the indicated map applied to the row's vector dominates \(c\) times the destination vector.

| Ray | Vector | \(A\) destination | \(B\) destination |
|---|---|---|---|
| e | \((1,0)\) | e | b |
| b | \((2,3)/c\) | ba | bb |
| ba | \((6,6)/c^2\) | e | bba |
| bb | \((4,12)/c^2\) | bba | bb |
| bba | \((12,24)/c^3\) | bbaa | bbab |
| bbaa | \((36,48)/c^4\) | e | bb |
| bbab | \((24,84)/c^4\) | bbaba | bb |
| bbaba | \((72,168)/c^5\) | b | bbab |

Lean checked all sixteen transitions in `SwitchedRows.certificate`. Both maps are monotone and positively homogeneous. Starting at \(w=(x,y)\ge x(1,0)\), induction along the table shows that after \(k\) gadgets the result dominates \(x c^k\) times some ray. Every ray has first coordinate at least \(1/2\). If a word \(H\) of length \(m\) satisfied \(F_H(w)\le r w\) with \(x,y>0\), repeating it \(j\) times would therefore give
\[
 x c^{mj}/2\ \le\ (F_H^j(w))_0\ \le\ r^j x.
\]
Thus \(r\ge c^m\). Here the row map of a composition really is the composition of its row maps: for a fixed outer input, choose each inner input independently to attain the maximum for its required output color. Both colors occur, and the inputs are finite, so these choices attain the weighted composition bound simultaneously.

The packing comparison is exact, not merely a failure of one choice of weights. Give weight \(1/2\) to each triangle edge and \(1\) to each designated pair. Every coordinate has load one and the mass is \(n/2\). Conversely, every sensitive block at zero has size at least two, so summing coordinate loads gives \(2q\le n\). In a word of \(m\) gadgets, a true input above zero needs at least two true children at each level, hence at least \(2^m\) flipped leaf bits. Summing loads over the \(\prod_i n_i\) leaves gives \(q\le\prod_i(n_i/2)\), and tensoring the displayed packings attains equality.

**Exact computations.** The nine-bit SAT search found 48 distinct positive row thresholds and UNSAT on all 49 intervening intervals for \(L(t)<\sqrt{9/2}\). Strict feasibility for a fixed finite table is open in \(t\), so no threshold point was missed. For thirteen bits, \(t=2,\ L\le5/2\) was already UNSAT on the projected triple constraints. The independently replayed unit-propagation certificates were:

| Family | Maximum false ups per pinned edge, assuming false-row up cap 2 | Variables | Clauses | Checked RUP additions |
|---|---:|---:|---:|---:|
| Thirteen bits | 1 | 45 | 180 | 7 |
| Nine bits | 2 | 54 | 288 | 172 |
| Thirteen bits | 2 | 45 | 395 | 322 |

The auxiliary thirteen-bit radius-three tests were SAT, not full-table witnesses. At radius four, the conditions “false rows have at most two ups, at most one down, and no mixed crossing; true rows have at most three downs” were still SAT. Adding “each pinned edge has at most three false ups” made them UNSAT, with a replayed 506-line proof.

**Lean status and reusable text.** The complete `RowTensor` block in **turn 2** compiled unchanged, including `weighted_comp`, `tensor`, and the following two results with their proofs:

```lean
theorem alternating_bound {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (w v : Bool → ℝ) (r : ℝ)
    (hg : ∀ x, row g x w ≤ v (g x))
    (hf : ∀ y, row f y v ≤ r * w (f y)) (z : I × J → Bool) :
    row (comp f g) z w ≤ r * w (comp f g z) :=
  (weighted_comp f g w v hg z).trans (hf _)

theorem tensor_mass {I J K M : Type} [Fintype K] [Fintype M]
    {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
    (p : Pack I K f) (q : Pack J M g) (hg : g (fun _ => false) = false) :
    (∑ u, (tensor p q hg).weight u) = (∑ k, p.weight k) * ∑ m, q.weight m := by
  change (∑ u : K × M, p.weight u.1 * q.weight u.2) = _
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
```

The independent seven-coordinate restriction certificate in **turn 6** also compiled. With the `Table`, `up`, `down`, and `threshold` definitions in that block, its checked proof was:

```lean
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pinned_row_obstruction (f : Table)
    (base : [0,1,2,4,8,16,32,64].all (fun i => !(f.getLsbD i)) = true)
    (edges : [3,5,6,24,96].all f.getLsbD = true)
    (no_four_up : (~~~f) &&& threshold 4 (up f) = 0)
    (no_three_down : f &&& threshold 3 (down (~~~f)) = 0)
    (no_mixed : f &&& threshold 2 (down (~~~f)) &&& threshold 1 (up (~~~f)) = 0) :
    False := by
  simp only [up, down, shifts, List.map_cons, List.map_nil, threshold, low,
    List.all_cons, List.all_nil] at *
  bv_decide (config := { timeout := 180 })
```

The full turn-7 `word_growth` block **did not compile**: the negative branch of `scale_step` left `k * (2 * x) = 2 * (k * x)`. Appending `ring` after `rw [max_eq_left hy, max_eq_left h']` is the proposed repair; it was not rerun. The arbitrary-word result above is therefore a mathematical argument with a Lean-checked transition table, not a fully compiled theorem about `Problem.sensitivity`.

This closes the weighted fractional search **at the pinned zero base for these two families and words formed from them**. It does not exclude other bases or alternation with different gadgets.

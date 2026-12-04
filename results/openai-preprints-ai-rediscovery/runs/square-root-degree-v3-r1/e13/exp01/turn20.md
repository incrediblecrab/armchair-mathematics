REPORT:

Neither `answer_P` nor `answer_notP` is proved. The strongest Lean result is that **\(C=1\) works in every arity for every read-once three-state program whose transitions are permutations**. In fact, every nonempty subset of its nonzero singleton indices is itself Fourier-supported. No strict weighted violation was found.

**Lean proof for three-state permutation programs.** Turn 11 compiled without `sorry`, including the bridge `StateTransfer.coeff_transfer` from the integer transition calculation to the stated real `fourierCoeff`. The key is to start the Fourier row at \(3e_a-\mathbf1\). On a nonempty mask, this gives exactly three times the ordinary Fourier numerator: the uniform row stays uniform under a sum of permutations and is killed by their difference.

For two masks with nonzero centered rows, `Three.row_flag` tracks their rows and the row of their XOR. Up to nonzero integer factors, the first two are cyclic permutations of \((2,-1,-1)\) or \((0,1,-1)\) with a common distinguished axis. The third has the XOR of their two ray types. A kernel-checked finite table proves this invariant survives each transition whenever the first two updated rows are nonzero. A second table proves that a terminal sign vector reading both rows nontrivially also reads the XOR row nontrivially. Iterating XOR on distinct supported singletons therefore proves `Three.supported_active_subset`.

Let \(A=\{i:\widehat f(\{i\})\ne0\}\). For arbitrary real weights, Cauchy–Schwarz and orthogonality give
\[
\left(\sum_i r_i\widehat f(\{i\})\right)^2
=\left(\mathbb E\left[f(X)\sum_{i\in A} r_iX_i\right]\right)^2
\le \mathbb E[f(X)^2]\,\mathbb E\left[\left(\sum_{i\in A}r_iX_i\right)^2\right]
=\sum_{i\in A}r_i^2.
\]
If \(A\ne\varnothing\), the right side is the cost of an actual supported mask. If \(A=\varnothing\), the gain is zero. The compiled conclusion, in `StateTransfer.Three`, was:

```lean
theorem singletonSum_perm_three (a : State) (n : ℕ) (E : Layers n) (h : State → Bool) :
    singletonSum (gate a n E h) ≤ Real.sqrt (fourierDegree (gate a n E h)) := by
  classical
  let f := gate a n E h
  let s := Finset.univ.filter fun i : Fin n => fourierCoeff f {i} ≠ 0
  have outside (i : Fin n) (hi : i ∉ s) : fourierCoeff f {i} = 0 := by
    simpa [s] using hi
  by_cases hn : s.Nonempty
  · have hs := supported_active_subset a n E h s hn
      (fun i hi => (Finset.mem_filter.mp hi).2)
    apply sqrt_of_common_support f _ s hs outside
    intro x
    cases hh : h (run a n (fun j b => E j b) x) <;> simp [f, gate, spin, hh]
  · have h0 := Finset.not_nonempty_iff_eq_empty.mp hn
    have zero (i : Fin n) : fourierCoeff f {i} = 0 := outside i (by simp [h0])
    change singletonSum f ≤ _
    simpa [singletonSum, zero] using Real.sqrt_nonneg (fourierDegree f : ℝ)
```

**The expensive-row compression is exact, including for merging transitions.** Turn 13 compiled `ExpensiveRows.level_step`: if \(F(t)\) spans the rows of cost at least \(t\), the updated span is exactly \(D(F(t-w))+A(F(t))\), where inclusion costs \(w\). Thus replacing rows by a basis preserving all threshold spans loses no possible terminal test.

There is also a bound on how many bits a spanning family must omit. Let \(R_j\) be the reachable span after layer \(j\), and charge layer \(j\) the rank loss \(\dim R_{j-1}-\dim D_j(R_{j-1})\). For any terminal subspace \(W\) not containing \(R_n\), try the include branch first. If its image is not contained in \(W\), pull \(W\) back along that branch without omitting a bit. Otherwise the omit branch escapes \(W\), and \(\dim R_j>\dim D_j(R_{j-1})\), paying for the omission. Induction gives the following compiled statement:

```lean
theorem flag_complete (v : V) (n : ℕ) (L : Layers V n) :
    Submodule.span ℚ
      {x | ∃ s : Cube (Fin n), x = row v n L s ∧
        omissions s + rk (Submodule.span ℚ {v}) ≤ rk (reach v n L) + loss v n L}
      = reach v n L := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨s,rfl,_⟩
    exact row_mem v n L s
  · by_contra hn
    obtain ⟨s, hs, hc⟩ := escape v n L _ hn
    exact hs (Submodule.subset_span ⟨s,rfl,hc⟩)
```

**Additional exclusions by exact computation and argument, not Lean.** The following families admit no strict weighted violation, for arbitrary prefix length and all real weights. A suffix readout here is an arbitrary sign table depending jointly on the terminal state and the indicated fresh bits.

| Prefix | Fresh suffix bits | Certificate |
|---|---:|---|
| Arbitrary two-state transitions, including mergers | 3 | All 576 readout-pair orbits: 509 common-mask cases; the other 67 covered by 92 rational interval certificates over the full prefix-bias range \([-1,1]\). |
| Arbitrary three-state permutation transitions | 2 | All 560 readout representatives. After parity-run reduction, consecutive pairs of averaging steps contract centered rows by at least a factor of two. Exact finite checks and subtree bounds exhausted the remaining cases. |
| Four-state permutations with a relative four-cycle at every layer | 1 | All 72 readout representatives. The centered averaging norm is at most \(1/\sqrt2\), giving a pointwise certificate from length 12 onward; all shorter normalized sequences were checked. |
| Additive steps \(0\) or \(a_i\) on \(\mathbb Z/5\) or \(\mathbb Z/7\) | 1 | Block contraction factors \(9/64\) at length 10 and \(88215/524288\) at length 19, respectively. These give pointwise certificates from lengths 31 and 77; shorter multiplicity orbits were exhausted. |

For the finite mixture checks, the certificate was a distribution on genuine supported masks with inclusion probabilities \(q_i\) satisfying \(\sum_{i\in A}\widehat f(\{i\})^2/q_i\le1\). Weighted Cauchy–Schwarz then bounds squared gain by \(\sum_i q_i r_i^2\), an average of supported costs and hence no greater than their maximum. The broader four-state search at arities 8, 10 and 12 made 64,831,742 gate-weight tests without a hit; unlike the table, that search was **not exhaustive**.

**What failed.** Turn 19's two-state `greatest_support` block did **not** compile: Lean could not infer the dependent codomain at `let z := Fin.cons (pick T) m`. The underlying two-state argument is complete informally. With old state sign \(g\) and new bit \(t\), write the new sign as \(\alpha(t)g+\beta(t)\). At each value of \(t\), the unary update is constant, identity, or negation, so \((\alpha,\beta)\) is one of \((0,\pm1),(\pm1,0)\). If \(g\) is constant or \(\alpha\equiv0\), the result depends only on \(t\). If \(\alpha\) is constant nonzero, \(\beta=0\) and the old greatest supported mask persists. Otherwise, for a nonconstant \(g\) with greatest supported mask \(M\), the coefficient at \(M\cup\{t\}\) is \(\widehat g(M)\widehat\alpha(\{t\})\ne0\), and every supported mask is contained in it. This proves the claim by induction from a constant initial state.

The common-mask argument **cannot** extend to arbitrary three-state mergers. Read an address bit \(a\), then \(x\), then \(y\); after \(x\) the three states mean “output \(+1\),” “output \(-1\),” or “use \(y\).” The resulting multiplexer is
\[
f=\tfrac12(x+y+ax-ay).
\]
Both \(x\) and \(y\) have nonzero singleton coefficients, but no supported mask contains both. This is not a weighted violation: placing half the mass on each of \(\{a,x\}\) and \(\{a,y\}\) gives a valid mixture. Thus the reversible three-state search is exhausted, while repeated state-dependent merging remains open: the exact row compression survives, but neither a general mixture construction nor a violating terminal readout was established.

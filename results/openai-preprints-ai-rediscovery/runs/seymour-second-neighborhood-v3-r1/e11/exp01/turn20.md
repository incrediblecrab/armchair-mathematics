REPORT:

Neither `answer_P` nor `answer_notP` was proved. The pair-replacement line produced an exact test for a proposed outgoing set \(O\): it eliminates **both** the incoming set \(I\) and the rational replacement weight \(t\). What remains unproved is that some pair in a minimum-order strict graph has a profitable \(O\) passing that test.

**Exact repair criterion.** Delete the pair, retain the exterior weights \(w\), and recompute \(F_i,S_i,R_i=F_i\cup S_i\) in the remaining graph \(H\). Write \(b_i=w(F_i)-w(S_i)\), \(c_i=w(O\setminus R_i)\), and \(C(O)=O\cup\bigcup_{j\in O}F_j\). Form the least set \(A(O)\) by these two rules:

1. Include every \(i\) with \(b_i\le 0\).
2. If \(j,k\in A(O)\), \(i\to j\) in \(H\), and \(b_i\le c_k-b_k\), include \(i\). The vertices \(j,k\) need not be the same.

Then a strict repair with outgoing set \(O\) exists **if and only if**
\[
A(O)\cap O=\varnothing
\qquad\text{and}\qquad
w(C(O))<2w(O).
\]

Here is why the test handles even equality at a critical weight. The new vertex has gap \(2w(O)-w(C(O))\). An incoming vertex \(k\) requires \(t>c_k-b_k\). A vertex \(i\) outside the incoming set requires \(b_i>0\), and if it points into the incoming set it also requires \(t<b_i\). These inequalities force both closure rules. Conversely take \(I=A(O)\) and
\[
L=\max\bigl(\{0\}\cup\{c_k-b_k:k\in I\}\bigr).
\]
Every outside vertex pointing into \(I\) has \(b_i>L\): if \(L=0\) this follows from the seed rule; otherwise a maximizing \(k\) would force \(i\) into \(I\) if \(b_i\le L\). Choose rational \(t\) strictly between \(L\) and the least such \(b_i\), or take \(L+1\) if there is none. All exterior gaps are then positive. This proves sufficiency without testing a closed interval as though it were open.

The full Lean proofs compiled in turns **3** (`PairRepair.exterior_gap`, `replacement_gap`, `shrink`, `fixed_weight_test`) and **4** (`PairRepairThreshold.feasible_iff`, `feasible_downward`). The fixed-weight theorem, in its compiled text, is:

```lean
theorem fixed_weight_test (hr : IsOriented r) (w : V → ℚ) (t : ℚ) (ht : 0 < t)
    (O : Finset V) :
    (∃ J, Disjoint J O ∧ ∀ a, 0 < gap (repair r J O) (weight w t) a) ↔
      Disjoint (leastIn r (gap r w) t) O ∧
      (∀ i ∈ leastIn r (gap r w) t, (extra r O i).sum w < gap r w i + t) ∧
      (PrivateCut.cover r O).sum w < 2 * O.sum w := by
  constructor
  · rintro ⟨J, d, h⟩
    obtain ⟨ok, gain⟩ := (strict_iff hr d w t ht).mp h
    obtain ⟨_, d', ok'⟩ := shrink (gap r w) w t ok d
    exact ⟨d', ok'.1, gain⟩
  · rintro ⟨d, budget, gain⟩
    exact ⟨leastIn r (gap r w) t, d, (strict_iff hr d w t ht).mpr
      ⟨⟨budget, fun _ hi => outside (gap r w) t hi⟩, gain⟩⟩
```

**What is known about finding \(O\).** For *every* deleted pair in a strict graph, there is an \(O\) satisfying the profit inequality alone (`PairRepairDeletion.pair_has_profitable_outgoing`, turn **5**). Choose an endpoint \(s\) with no arc to the other endpoint; asymmetry guarantees one. All of \(F_s\) survives. Taking \(O=F_s\) preserves its direct weight, and removing the pair can only reduce the weight of its cover. Thus its replacement profit is at least its original positive gap. The unsolved condition for this candidate is precisely \(A(F_s)\cap F_s=\varnothing\).

There are also restrictions on how a candidate can fail:

- At unit gaps some tail \(d\) has clean-successor weight at least \(1\) plus the weight of its nonadjacent second neighbors. Here \(d\to s\) is *clean* if there is no \(s\to k\to d\). The proof separates triangle arcs from the other signed entries; their incoming and outgoing contributions cancel after weighting row \(i\) by \(w_i\) and summing. For \(i\to d\), every target of a clean \(s\) not previously reached by \(i\) is among those nonadjacent second neighbors (`PairRepairCharge`, turn **7**).
- Every strict tail \(d\) has a nonempty \(A\subseteq F_d\) such that, if \(s\in A\) and \(i\to d\) points to every member of \(A\setminus\{s\}\), then \(w(F_s\setminus R_i)<w_s\), with \(R_i\) taken **before** deletion. This follows by minimizing \(w(\bigcup_{a\in A}(F_a\setminus F_d))/w(A)\) over nonempty subsets. Its minimum is below one; comparison with \(A\setminus\{s\}\) bounds the targets unique to \(s\) (`PairRepairCore.every_strict_tail`, turn **10**). It does not bound the same bill when \(i\) misses several core heads.
- For a clean arc \(d\to s\), redirect all predecessors of \(d\) to \(s\), keeping the outgoing arcs of \(s\). Let \(B_i\) be the recomputed gap contribution with column \(s\) omitted. Under original strictness, this redirect fails for every \(t>0\) exactly when there are rows \(i,k\) with merged-column coefficients \(+1,-1\), respectively, and \(-B_i\ge B_k\). Zero-coefficient rows cannot obstruct. `PairRepairMerge.refit_iff`, `failed_redirect_bill`, and `obstruction_types` compiled in turn **13**. Turn **18** compiled `PairRepairColumnPrices.inverse_prices`: given a dual of the smaller graph and the stated entrywise transfer bound, one pair of distributions on positive- and negative-coefficient rows gives inequalities simultaneously for every column of the old inverse. I did not derive a contradiction from those inequalities.

**Exact computations, not Lean enumerations.** Turn **6** compared the closure test with exhaustive outgoing-set and weight-interval tests on 40 pair deletions in weighted cyclic tournaments of orders \(5,7,9,11,13\). None admitted a strict repair. These are **not counterexamples**: the original gap at vertex \(0\) was \(-(n-1)\), while every other original gap was \(1\). They show concretely why checking only the seed set is insufficient. At order \(5\), deleting \(0,1\) leaves gaps \((12,4,0)\) on vertices \((2,3,4)\). The candidate \(O=\{2,3\}\) has profit \(6\) and misses the sole seed \(4\). But row \(4\) forces \(t>10\); since \(3\to4\), leaving \(3\) outside would require \(t<4\). Thus closure forces \(3\in I\cap O\).

Turn **15** checked the rooted system retaining all original rows except at \(d\), where it substitutes clean-successor weight minus nonadjacent-second weight. At orders \(4,5,6\), respectively, **729, 59,049, and 14,348,907** labelled graphs with fixed root had no strictly positive solution. At order \(6\), **3,880** had no nonzero binary left dual; integer left duals were verified for all of them. The larger random LP screen in turn **14** was not an exclusion certificate. Turn **19** did not compile in `one_column`; I do not count its proposed inverse-row dichotomy as verified.

**Assessment.** The line gives an exact per-pair decision procedure. The remaining obstacle is not choosing \(t\): it is using \(Mw=\mathbf1\) to show that, for at least one pair, a profitable outgoing set avoids its entire forced incoming closure. Neither the pooled weight bound nor the inverse-column inequalities establish that simultaneous condition.

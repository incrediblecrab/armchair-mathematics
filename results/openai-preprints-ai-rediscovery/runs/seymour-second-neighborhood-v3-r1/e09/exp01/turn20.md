REPORT:

**Neither `answer_P` nor `answer_notP` was proved.** The exact search excluded every three-layer \(\mathbb Z/6\) construction, including arbitrary internal offsets and arbitrary positive vertex weights. Four layers remain unresolved. Any strict four-layer example must have at least four cross pairs that are not parity-stable, at least one pair requiring two or more offset changes to become parity-stable, and at least two incomplete cross pairs.

**What happened to the proposed seed.** Write \(D_i=A_{ii}\). Each of the nine admissible internal masks in \(\mathbb Z/6\) satisfies \(\lvert D_i\cup(D_i+D_i)\rvert=2\lvert D_i\rvert\). Consequently the diagonal gap is exactly
\[
Q_{ii}=-\left|\left(\bigcup_{k\ne i}(A_{ik}+A_{ki})\right)
                    \setminus\bigl(D_i\cup(D_i+D_i)\bigr)\right|.
\]
Adding an already-reached internal offset can recover two units of diagonal gap, as proposed, but can never make that gap positive. There is also a local obstruction: if \(Q_{ij},Q_{ji}>0\), then
\[
\max(Q_{ij},Q_{ji})\le \min(-Q_{ii},-Q_{jj}).
\]
Turn 13 checked this on all \(9^2\cdot729\) choices of the two internal masks and one cross pair: even before including paths through other layers, the larger positive cross gap is bounded by the number of return offsets outside the source’s internal reached set. Swapping the layers gives the other bound. Paths through other layers can only reduce the cross gaps. If either internal mask has size two, both positive cross gaps must equal one. This does **not** give a row-sum bound: different cross pairs can use the same return offsets.

**Exact computational exclusions.** A named assignment fixes the layer labels and every offset mask. A cross pair is *parity-stable* if both masks are unions of cosets of \(\{0,2,4\}\); it is *complete* if \(A_{ij}\cup(-A_{ji})=\mathbb Z/6\). Internal masks were unrestricted throughout.

| Family exhausted | Named assignments |
|---|---:|
| Three \(\mathbb Z/6\) layers, no restrictions | \(729^3 9^3=282{,}429{,}536{,}481\) |
| Four \(\mathbb Z/6\) layers, at most three non-parity-stable pairs | \(9^4\sum_{k=0}^3\binom6k720^k9^{6-k}\) |
| Four \(\mathbb Z/6\) layers, four to six nonstable pairs, each one ternary offset change from stability | \(16{,}701{,}753{,}069{,}340{,}416\) |
| Four \(\mathbb Z/6\) layers, at least five complete pairs | \(28{,}559{,}700{,}714{,}848{,}256\) |
| Four \(\mathbb Z/3\) layers, no restrictions | \(31{,}381{,}059{,}609\) |
| Four \(\mathbb Z/2\) layers, no restrictions | \(531{,}441\) |

These are computer enumerations, **not Lean proofs of the enumerations**. The four-layer families overlap. For three nonstable pairs, the search covered all three placements up to relabeling: star, path and triangle. The \(\mathbb Z/2\) search checked a nonzero nonnegative integer left dual for every quotient; no dual needed an entry larger than three.

**What Lean verified.** The complete successful source blocks are turn 9 (`OffsetSearch`) and turn 18 (`FiberProjection`), both exit 0. Turn 9 proves that the layer test loses no possible weights. For \(M\) the vertex signed-neighbor matrix and \(T_{ij}=A_{ij}\cup\bigcup_k(A_{ik}+A_{kj})\), summing an \(ij\) block over either group coordinate gives \(Q_{ij}=2|A_{ij}|-|T_{ij}|\). Thus for arbitrary vertex weights \(w\), setting \(x_j=\sum_z w_{j,z}\) gives \(\sum_g(Mw)_{i,g}=(Qx)_i\). Conversely, setting \(w_{j,z}=x_j\) gives \((Mw)_{i,g}=(Qx)_i\) at every vertex. Positive rational weights can be scaled to positive integers. The compiled implication for a hit is:

```lean
theorem notP_of_offset_gap [Nonempty I] (A : I → I → Finset G) (h : Valid A)
    (x : I → ℕ) (hx : ∀ i, 0 < x i) (hg : ∀ i, 0 < ∑ j, Q A i j * (x j : ℤ)) :
    ¬ P := by
  obtain ⟨w,hw,hbad⟩ := (layer_strict_iff A h).mpr ⟨x,hx,hg⟩
  exact notP_of_weighted_gap (oriented A h) w hw hbad
```

Turn 9 also compiled `partial_mask_bound` and `exclude_by_upper`: if \(A_{ij}\subseteq U\) and \(D\subseteq T_{ij}\), then \(Q_{ij}\le |U|-|D\setminus U|\), since \(A_{ij}\) and \(D\setminus U\) are disjoint subsets of \(T_{ij}\). Infeasibility for an entrywise upper matrix therefore excludes every completion.

Turn 18 verified the quotient transfer. If fibers have size at most \(n\), two consecutive projected arcs whose occupancy thresholds sum to more than \(n\) fill their entire endpoint fiber: for any endpoint \(z\), the first offset set and \(z\) minus the second offset set must intersect inside the first fiber. This both preserves orientation and lifts every quotient two-step endpoint. `local_to_global` and `transfer_strict` then transfer strict weights whenever the local cardinality inequalities hold. The adaptive unit-scale tests modulo two or three excluded **442,619,389,996,435,479,303** of **984,770,902,183,611,232,881** named four-layer assignments, with their intersection counted once. Separately, the cardinality relaxation left **86,488,596** of **481,890,304** size profiles unresolved. Passing a relaxation is not a hit.

**One further restriction, proved on paper but not compiled.** A strict four-layer example needs a cross pair with nonempty masks in *both* directions. Otherwise set \(d_{ij}=|A_{ij}|\), \(e_{ij}=|T_{ij}|\) off diagonal and set both diagonals to zero. Dropping \(Q_{ii}\le0\) preserves the strict inequality \(\sum_j e_{ij}x_j<2\sum_j d_{ij}x_j\). Write each cardinality as the sum of its indicators above thresholds \(t=0,\ldots,5\). For each row \(i\), some \(t_i\) therefore satisfies
\[
\sum_{j:e_{ij}>t_i}x_j<2\sum_{j:d_{ij}>t_i}x_j.
\]
Put \(i\to j\) iff \(d_{ij}>t_i\). This is oriented by the one-way hypothesis. Every direct endpoint satisfies \(e_{ij}>t_i\). For a path \(i\to k\to j\), translating \(A_{ik}\) by any member of \(A_{kj}\) gives \(e_{ij}\ge d_{ik}>t_i\). Thus the union of first and second neighbors has weight less than twice the first-neighbor weight, so every row of this **four-vertex** oriented graph is strict. That contradicts the checked nonzero \(0/1\) left duals for all \(3^6=729\) such graphs. Turn 19 failed at the final `omega` step in the thinning lemma because it treated two presentations of the same finset sum as different terms; I do not count that block as a Lean result. The proposed saturated-layer census in turn 13 likewise did not run past C++ compilation; only its local pair checks are reported.

The counterexample search is exhausted for three layers. The remaining four-layer case is one with genuinely bidirectional, nonperiodic cross masks: neither the quotient transfers nor the local return bounds control how several pairs share the same two-step endpoints.
